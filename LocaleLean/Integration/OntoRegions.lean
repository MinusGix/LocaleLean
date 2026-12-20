/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ExactRemoval
import LocaleLean.SigmaSublocale.CoframeMaps

/-! # When adjoining decisions gives every region by pullback

A finite list of decisions always works. A decreasing sequence also
works if it removes its intersection. Off the nth alarm only the
first n decisions are needed.
-/

namespace SigmaSublocale
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y] (b : X →σ Y)

theorem onto_of_opens (fit : IsFitted Y)
    (h : ∀ v, ∃ A, pullback b A = openSub v) : Function.Surjective (pullback b) := by
  choose F e using h
  intro A
  let I := {v : Y // A ≤ openSub v}
  refine ⟨⨅ v : I, F v.val,?_⟩
  rw [(coframe_pullback _).map_iInf]
  simp_rw [e]
  exact le_antisymm (fit _ _ fun v l => _root_.iInf_le (fun z : I => openSub z.val) ⟨v,l⟩)
    (_root_.le_iInf fun v => v.property)

theorem onto_of_split (fit : IsFitted Y) (u : X)
    (left : ∀ v, ∃ x, b x = v ⊓ b u) (right : ∀ v, ∃ x, b x = v ⊔ b u) :
    Function.Surjective (pullback b) := by
  apply onto_of_opens b fit
  intro v
  obtain ⟨a,h⟩ := left v
  obtain ⟨d,k⟩ := right v
  refine ⟨openSub a ⊔ (openSub d ⊓ closedSub u),?_⟩
  rw [pullback_sup,(coframe_pullback b).map_inf,pullback_openSub,pullback_openSub,
    LocaleLean.Integration.Conditioning.pullback_closed,h,k,openSub_inf,openSub_sup,inf_sup_right,
    (openSub_isCompl_closedSub _).inf_eq_bot,sup_bot_eq,← inf_sup_left,
    (openSub_isCompl_closedSub _).sup_eq_top,inf_top_eq]

end SigmaSublocale

open Order SigmaCompleteLattice
open SigmaSublocale
noncomputable section
namespace LocaleLean.Integration.Conditioning
variable {X : Type*} [SigmaFrame X] (μ : SigmaValuation X) [μ.IsFiniteValuation]
  (fit : IsFitted X) {ι : Type*}

theorem finite_onto (E : ι → X) {T : Set ι} (fin : T.Finite) :
    Function.Surjective (pullback (base fit (requests μ E T))) := by
  induction T, fin using Set.Finite.induction_on with
  | empty =>
    apply onto_of_opens _ (fitted _ _)
    intro A
    obtain ⟨U, h⟩ := off_requests fit (μ := μ) (E := E) (S := ∅) (D := ⊤)
      (by simp) A.property
    rw [SigmaFrameHom.map_top, inf_top_eq] at h
    exact ⟨openSub U,(pullback_openSub _ _).trans
      (congrArg openSub (incl_injective fit _ h.symm))⟩
  | @insert i T _ _ ih =>
    let w := widen μ fit E (Set.subset_insert i T)
    have k := onto_of_split w (fitted _ _) _ (widen_parts μ fit E T i).1
      (widen_parts μ fit E T i).2
    intro A
    obtain ⟨B,rfl⟩ := k A
    obtain ⟨Z,rfl⟩ := ih B
    exact ⟨Z,pullback_comp w (base fit _) Z⟩

theorem nested_onto {E : ℕ → X} (a : Antitone E)
    (k : pullback (base fit (requests μ E Set.univ))
      (SigmaSublocale.iInf fun i => openSub (E i)) = ⊥) :
    Function.Surjective (pullback (base fit (requests μ E Set.univ))) := by
  let t := requests μ E Set.univ
  let b := base fit t
  apply onto_of_opens b (fitted _ _)
  intro V
  have l (n : ℕ) : ∃ A, pullback b A = openSub V ⊔ pullback b (openSub (E n)) := by
    let T := Set.Iio n
    let w := widen μ fit E (Set.subset_univ T)
    obtain ⟨B,e⟩ := lift_off μ fit T (E n)
      (E := E) (fun i h => a (le_of_not_gt h)) V
    obtain ⟨A,h⟩ := finite_onto μ fit E (Set.finite_Iio n) (openSub B)
    have r : pullback b A = pullback w (pullback (base fit (requests μ E T)) A) :=
      pullback_comp w (base fit (requests μ E T)) A
    exact ⟨A,by rw [r,h,pullback_openSub,e,openSub_sup,pullback_openSub]⟩
  choose F h using l
  refine ⟨⨅ n, F n,?_⟩
  rw [(coframe_pullback b).map_iInf]
  simp_rw [h]
  rw [← sup_iInf_eq,← (coframe_pullback b).map_iInf]
  rw [SigmaSublocale.iInf_eq_sInf] at k
  exact (congrArg (openSub V ⊔ ·) k).trans (sup_bot_eq _)

end LocaleLean.Integration.Conditioning
end
