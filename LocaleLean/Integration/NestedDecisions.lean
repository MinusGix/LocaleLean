/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.FiniteDecisions
import LocaleLean.Integration.CountableRemoval

/-! # Exactly what is lost on deciding a nested sequence?

When deciding the sequence, outside the nth alarm only the first n
decisions can ever matter. Finite decisions reflect all sublocales on
a faithful base. Hence every removed part lies in all the alarms.
-/

open scoped LocaleIntegral
open SigmaSublocale (IsFitted openSub pullback RemovesExactly)
namespace LocaleLean.Integration.Conditioning
open SigmaValuation Reals SigmaCompleteLattice
noncomputable section
universe u
variable {X : Type u} [SigmaFrame X] (μ : SigmaValuation X) [IsFiniteValuation μ]
  (fit : IsFitted X) {E : ℕ → X}

/-- Outside U, decisions concerning opens below U contribute no new
reports. Joining with U describes restriction to its closed complement. -/
private theorem lift_off (T : Set ℕ) (U : X) (sub : ∀ i, i ∉ T → E i ≤ U)
    (A : Space fit (requests μ E Set.univ)) :
    ∃ B, widen μ fit E (Set.subset_univ T) B =
      A ⊔ base fit (requests μ E Set.univ) U := by
  let s := requests μ E T
  let t := requests μ E Set.univ
  let b := embed μ fit
  suffices aux : ∀ a, Test fit t a → Test fit s (a ⊔ b U) by
    exact ⟨⟨_, aux _ A.property⟩, rfl⟩
  intro a ha
  induction ha with
  | old V => exact .union (.old V) (.old U)
  | read i W =>
    by_cases h : i.val ∈ T
    · exact .union (Test.read (s := s) ⟨i.val, h⟩ W) (.old U)
    obtain ⟨V, c⟩ := complemented μ fit (E i)
    let S : Clopen (Hull μ fit) := ⟨_, V, c⟩
    have e : price fit (t i) = S.χ :=
      Version.unique fit (faithful μ fit) (price_spec fit _) (event_version _ _ _ c)
    obtain ⟨P, hp⟩ := char_slice b S (.inr rfl) W
    have full : S.compl ⊔ b U = ⊤ :=
      top_unique (c.symm.sup_eq_top.ge.trans (sup_le_sup le_rfl (b.monotone (sub i h))))
    have q := congrArg (fun z => z ⊔ b U) hp
    simp only [sup_inf_right, full, inf_top_eq] at q
    rw [e, q]
    exact .union (.old P) (.old U)
  | meet _ _ x y => rw [sup_inf_right]; exact .meet x y
  | @union a d _ _ x y =>
    have q : a ⊔ d ⊔ b U = (a ⊔ b U) ⊔ (d ⊔ b U) := by
      rw [sup_sup_sup_comm, sup_idem]
    rw [q]
    exact .union x y
  | join f _ ih => rw [σSup_sup_eq]; exact .join _ ih

theorem removed_le_alarm (faith : Random.IsFaithful μ) (anti : Antitone E)
    {Z : SigmaSublocale X} (h : pullback (base fit (requests μ E Set.univ)) Z = ⊥)
    (n : ℕ) : Z ≤ openSub (E n) := by
  let T := Set.Iio n
  let s := requests μ E T
  let t := requests μ E Set.univ
  let w := widen μ fit E (Set.subset_univ T)
  let b := base fit s
  let F := pullback b Z
  have le : pullback w F ≤ pullback (base fit t) Z :=
    SigmaSublocale.le_pullback_of_forall _ _ _ fun _ _ a =>
      SigmaSublocale.pullback_of_rel w (SigmaSublocale.pullback_of_rel b a)
  have inj : Function.Injective w :=
    fun _ _ q => incl_injective fit s (congrArg (incl fit t) q)
  have e : (pullback w F).rel (w (b ⊥)) (w (b ⊤)) :=
    le _ _ (by rw [show pullback (base fit t) Z = ⊥ from h]; trivial)
  have m : F.rel (b ⊥ ⊔ b (E n)) (b ⊤ ⊔ b (E n)) :=
    SigmaSublocale.ReflectsSublocales.project inj F (· ⊔ b (E n)) (· ⊔ w (b (E n)))
      (fun _ => w.map_sup _ _) (lift_off μ fit T (E n)
        (E := E) (fun i bad => anti (le_of_not_gt bad)))
      (fun _ _ a => F.sup_congr a (F.refl _)) (fun _ _ => sup_inf_right _ _ _)
      (fun _ => σSup_sup_eq _ _) e
  rw [← b.map_sup, ← b.map_sup, bot_sup_eq, top_sup_eq] at m
  have q := finite_reflects μ fit faith E (Set.finite_Iio n) _ _ _ m
  have r (V : X) : Z.rel (V ⊓ E n) V := by
    simpa only [inf_top_eq] using Z.inf_congr (Z.refl V) q
  intro A B a
  exact Z.trans (Z.symm (r A)) ((show A ⊓ E n = B ⊓ E n from a).symm ▸ r B)

/-- Under the cost bound, the intersection is the largest old part
that disappears when the entire sequence is decided. -/
theorem decisions_exact (faith : Random.IsFaithful μ) (anti : Antitone E)
    (small : ∀ n, (μ (E n)).toReal < 1 / (n + 1 : ℝ)) :
    RemovesExactly (base fit (requests μ E Set.univ))
      (SigmaSublocale.iInf fun i => openSub (E i)) := by
  intro Z
  refine ⟨fun h => SigmaSublocale.le_iInf _ _ (removed_le_alarm μ fit faith anti h), fun le => ?_⟩
  let s := requests μ E Set.univ
  obtain ⟨W, cov, c⟩ := cover_complements (law_faithful fit s) _ (law_base fit s) small
    (fun i => request_decided μ fit (Set.mem_univ i))
  exact pullback_eq_bot_of_cover _ (U := E) cov
    (fun i => le.trans (SigmaSublocale.iInf_le _ i)) (fun i => (c i).inf_eq_bot)

end
end LocaleLean.Integration.Conditioning
