/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ClosedConstraints

/-! # Exact prescribed prices on a closed region using ambient clopens -/

open scoped ENNReal
open SigmaSublocale SigmaValuation SigmaValuation.FiniteLaw SigmaCompleteLattice
open LocaleLean.Integration LocaleLean.Integration.ClopenCuts
noncomputable section
namespace LocaleLean.Integration.NullMatching
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y] {μ : FiniteLaw X} {ν : FiniteLaw Y}
  {A B F G T : SigmaSublocale X} {a b c d : Clopen X}
local notation "L" => SigmaSublocale X

theorem Closed.comap_mask (h : Closed F) (d : Clopen F.Quotient) :
    Closed (F.comap (mask d)) := by
  obtain ⟨u,e⟩ := mask_closed d
  rw [e]
  induction u using SigmaSublocale.Quotient.inductionOn
  rename_i v
  rw [comap_closedSub_mk]
  exact h.inf ⟨v,rfl⟩

theorem Closed.lift (h : Closed F) (s : Splittable μ) (d : Clopen F.Quotient) :
    ∃ c : Clopen X, F ⊓ mask c = F.comap (mask d) := by
  let P := F.comap (mask d)
  let Q := F.comap (mask dᶜ)
  have t := (comapOrderIso F).isCompl_iff.mp (mask_comp d)
  have k : Disjoint P Q := disjoint_iff.mpr (congrArg Subtype.val t.inf_eq_bot)
  have u : P ⊔ Q = F := congrArg Subtype.val t.sup_eq_top
  obtain ⟨c,p,q⟩ := (h.comap_mask d).separate (h.comap_mask dᶜ) s k
  have z : Q ⊓ mask c = ⊥ := ((mask_comp c).symm.disjoint.mono_left q).eq_bot
  refine ⟨c,?_⟩
  calc
    F ⊓ mask c = (P ⊔ Q) ⊓ mask c := congrArg (· ⊓ mask c) u.symm
    _ = P := by rw [inf_sup_right,z,sup_bot_eq,inf_eq_left.mpr p]

namespace Splittable
variable (s : Splittable μ)

include s in
theorem quotient_atoms (F : L) (A : SigmaSublocale F.Quotient) : ¬ IsAtom A :=
  fun t => s.atoms _ (((comapOrderIso F).isAtom_iff A).mpr t).of_isAtom_coe_Iic

def onPart (s : Splittable μ) (F : L) : FiniteLaw F.Quotient :=
  ⟨Random.onSublocale μ.val s.fit F,inferInstance⟩

theorem at_part (h : IsComplemented F) : Splittable (s.onPart F) :=
  ⟨Random.onSublocale_faithful μ.val s.fit F s.faith h,s.gen.quotient F,s.quotient_atoms F⟩

theorem part_top (F : L) : s.onPart F ⊤ = μ.price F :=
  (Random.onSublocale_top μ.val s.fit F).trans (s.ordinary F).symm

theorem part_mask (F : L) (d : Clopen F.Quotient) :
    amount μ (F.comap (mask d)) = cost (s.onPart F).val d := by
  unfold amount cost
  rw [s.ordinary,← Random.onSublocale_outer μ.val s.fit,mask,
    SigmaValuation.outerSub_openSub]
  rfl

include s in
theorem cut_closed (h : Closed F) {r : ℝ} (n : 0 ≤ r) (l : r ≤ amount μ F) :
    ∃ c : Clopen X, amount μ (F ⊓ mask c) = r := by
  have t := s.at_part h.comp
  have b : r ≤ cost (s.onPart F).val ⊤ := by
    change r ≤ ((s.onPart F) ⊤).toReal
    rwa [s.part_top]
  obtain ⟨d,_,e⟩ := ClopenCuts.cut t.faith t.gen t.atoms ⊤ n b
  obtain ⟨c,k⟩ := h.lift s d
  exact ⟨c,(congrArg (amount μ) k).trans ((s.part_mask _ d).trans e)⟩

end Splittable

end LocaleLean.Integration.NullMatching
end
