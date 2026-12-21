/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ShiftEquivariance
import LocaleLean.Integration.MeasuredSelection

/-! # Recovering negative observations from positive ones

The controlled flip and the shift generate the whole observable logic
from one positive test using just meets and countable joins. No closure
under taking arbitrary complements is assumed.
-/

open Order SigmaValuation SigmaSublocale SigmaCompleteLattice LocaleLean.Integration
noncomputable section
namespace CantorSpace.NullPieces
open NoAlarm Toggle
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale X
local notation "μ" => randomValuation
namespace Coordinates
local notation "Ω" => (ℕ → Bool)
local notation "W" => ExactCompletion Exact

theorem all_positive_cover : σSup bit = ⊤ := by
  apply shift_ergodic (z := 1) one_ne_zero
  · rw [SigmaFrameHom.map_σSup]
    exact σSup_le _ _ fun n => (perm_bit _ _).le.trans (le_σSup _ _)
  intro h
  have l := bot_unique ((le_σSup bit 0).trans_eq h)
  exact (heads_ne {0} (Finset.singleton_nonempty _)).1 l

theorem negative_part (i : ℕ) (h : i ≠ index 0) :
    openSub (bit i) ⊓ openSub control = openSub (bit i) ⊓ gate (openSub (bit i)) := by
  let U := openSub (bit i)
  have c : IsCompl U (action others U) := by
    unfold U
    rw [action_open,openSub_eq_closedSub (bit_split others i h)]
    exact closedSub_isCompl_openSub _
  change U ⊓ openSub control =
    U ⊓ (U ⊓ openSub control ⊔ action others U ⊓ closedSub control)
  rw [inf_sup_left,← inf_assoc,inf_idem,← inf_assoc,c.inf_eq_bot,bot_inf_eq,sup_bot_eq]

variable {S : Set L} (h : Observable.KernelFamily S) (stepS : shift 1 '' S = S)

theorem test_orbit {f : ℤ → L} (e : ∀ i, shift 1 (f i) = f (i + 1))
    (m : f 0 ∈ S) (k : ℤ) (r : shift 1 '' S = S) : f k ∈ S := by
  induction k using Int.induction_on with
  | zero => exact m
  | succ i l =>
    rw [← e]
    exact r ▸ Set.mem_image_of_mem _ l
  | pred i l =>
    obtain ⟨y,t,c⟩ := (show f (-(i : ℤ)) ∈ shift 1 '' S by rw [r]; exact l)
    have b := (shift 1).injective (show shift 1 y = shift 1 (f (-(i : ℤ) - 1)) from
      c.trans (by rw [e,sub_add_cancel]))
    exact b ▸ t

include h in
theorem recover_negative (gateS : Set.MapsTo gate S S) (p : ∀ i, test i ∈ S) :
    openSub control ∈ S := by
  have r (i : ℕ) : openSub (bit i) ⊓ openSub control ∈ S := by
    by_cases n : i = index 0
    · rw [n,← openSub_inf,split.inf_eq_bot,openSub_bot]
      exact h.bot
    have t : openSub (bit i) ∈ S := by
      obtain ⟨j,rfl⟩ := index.surjective i
      exact p j
    rw [negative_part i n]
    exact h.inf _ t _ (gateS t)
  have l := h.join _ r
  have eq : (⨆ i, openSub (bit i) ⊓ openSub control) = openSub control := by
    simp_rw [inf_comm (openSub (bit _))]
    have d := inf_openSub_σSup (openSub control) bit
    rw [SigmaSublocale.iSup_eq_sSup,all_positive_cover,openSub_top,inf_top_eq] at d
    exact d.symm
  exact eq ▸ l

include h stepS in
theorem positive_generates (gateS : Set.MapsTo gate S S) (m : test 0 ∈ S) :
    Set.range openSub ⊆ S := by
  have p (i : ℤ) : test i ∈ S := test_orbit (shift_test 1) m i stepS
  have a : closedSub (bit (index 0)) ∈ S := by
    rw [← openSub_eq_closedSub split.symm]
    exact recover_negative h gateS p
  have e (i : ℤ) : shift 1 (closedSub (bit (index i))) = closedSub (bit (index (i+1))) := by
    have c := (shift 1).isCompl_iff.mp (openSub_isCompl_closedSub (bit (index i)))
    rw [show shift 1 (openSub (bit (index i))) = test (i+1) from shift_test 1 i] at c
    exact c.right_unique (openSub_isCompl_closedSub _)
  intro D d
  replace d := (coordinate_iff D).mpr d
  induction d with
  | bot => exact h.bot
  | top => exact h.top
  | yes i => exact p i
  | no i c =>
    rw [← (openSub_isCompl_closedSub (bit (index i))).right_unique c]
    exact test_orbit (f := fun n => closedSub (bit (index n))) e a i stepS
  | inf _ _ l r => exact h.inf _ l _ r
  | join f _ r => exact h.join f r

end Coordinates
end CantorSpace.NullPieces
end
