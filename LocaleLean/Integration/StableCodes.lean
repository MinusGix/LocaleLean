/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.FreeBits
import LocaleLean.Integration.NullSize
import LocaleLean.Integration.OverlapLevels

/-! # Codes that survive adding any region with countable subcovers

There is a family of continuum many regions inside a common member of
the smallest overlap level. Each is separated from the others by an
open, even after any one countably testable region is added to them.
-/

open scoped ENNReal
namespace CantorSpace.NullPieces.BlockCodes
open SigmaSublocale SigmaCompleteLattice LocaleLean.Integration NoAlarm Toggle Order
noncomputable section
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale X
local notation "μ" => randomValuation
local notation "Ω" => (ℕ → Bool)
local notation "R" => Set ℕ

theorem universal_without : universal ∈ withoutMeets ℕ L := by
  intro Y l r
  by_contra n
  let C (j : ℕ) : Clopen X := ⟨_,_,(event_complemented (Nat.pair 0 j)).choose_spec⟩
  obtain ⟨v,h,m⟩ := SigmaValuation.RegularAvoidance.avoid_sequence randomValuation_faithful
    random_clopen_cover random_basis r n C arbitrarily_cheap
  exact m (l.trans (universal_le h))

theorem still_proper (S : R) {v : X} (p : (μ) v ≤ (2⁻¹ : ℝ≥0∞) ^ 2) :
    alarmFor S ⊔ v ≠ ⊤ := by
  have l := (alarm_le S (σSup event)).mpr (fun n _ => le_σSup _ n)
  have q := ((μ).mono l).trans (TailLaw.countable_subadditive _ μ)
  rw [total] at q
  have m := ((μ).map_sup (alarmFor S) v).trans (add_le_add q p)
  intro e
  rw [e,SigmaValuation.IsProbabilityValuation.measure_top] at m
  have k := ENNReal.toReal_mono (by finiteness) m
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at k
  norm_num at k

def test (s : R) : X := alarmFor (chosen s)

def slice (s : R) : L :=
  universal ⊓ closedSub (test s) ⊓ ⨅ t : R, ⨅ _ : s ≠ t, openSub (test t)

theorem slice_le (s : R) : slice s ≤ universal := inf_le_left.trans inf_le_left

theorem slice_diff {s t : R} (d : s ≠ t) : slice s ≤ openSub (test t) :=
  inf_le_right.trans ((_root_.iInf_le _ t).trans (_root_.iInf_le _ d))

theorem slice_resists (s : R) {K : L} (h : HasCountableSubcover K) :
    ¬ slice s ≤ K ⊔ openSub (test s) := by
  obtain ⟨v,f,p,c⟩ := free_cover h
  let w := test s ⊔ v
  let Z := clearCongr (SigmaIdeal.principal w)
  have l : Z ≤ slice s := by
    refine le_inf (le_inf ?_ ?_) ?_
    · apply _root_.le_sInf
      rintro _ ⟨u,t,rfl⟩
      apply invariant_core_le _ _ _ f
      intro k
      obtain ⟨n,r,e⟩ := t k
      exact ⟨_,r.trans (Nat.right_le_pair _ _),reserved _ n,e⟩
    · exact (le_closedSub_iff_rel_bot _ _).mpr
        (Z.symm ((clearCongr_rel_bot _ _).mpr (show test s ≤ w from le_sup_left)))
    refine _root_.le_iInf fun t => _root_.le_iInf fun a => ?_
    obtain ⟨i,d⟩ := distinct a
    exact invariant_core_le _ _ _ f fun k => ⟨_,Nat.right_le_pair _ _,d k,
      (alarm_le _ _).mp le_rfl _ (selected t i k)⟩
  intro m
  have le : Z ≤ openSub w := l.trans (m.trans
    (sup_le (c.trans (openSub_mono le_sup_right)) (openSub_mono le_sup_left)))
  have z : Z.rel ⊥ w := (clearCongr_rel_bot _ _).mpr (le_refl w)
  have b := Z.trans z (Z.symm ((le_open_iff_top_rel _ _).mp le))
  exact still_proper (chosen s) p (top_unique ((clearCongr_rel_bot _ _).mp b))

def code (A : Set R) : L := SupSet.sSup (slice '' A)

theorem code_le {A : Set R} {Z : L} : code A ≤ Z ↔ ∀ s ∈ A, slice s ≤ Z := by
  rw [code,_root_.sSup_le_iff]
  exact Set.forall_mem_image

theorem code_mono : Monotone code := fun _ _ l => sSup_le_sSup (Set.image_mono l)

theorem code_small (A : Set R) : code A ≤ universal := code_le.mpr fun _ _ => slice_le _

/-- A countably testable summand cannot hide any of the bits. -/
theorem compare {A B : Set R} {K : L} (h : HasCountableSubcover K)
    (l : code A ≤ K ⊔ code B) : A ⊆ B := by
  intro s a
  by_contra n
  exact slice_resists s h (((code_le.mp l) s a).trans (sup_le_sup le_rfl
    (code_le.mpr fun _ m => slice_diff (by rintro rfl; exact n m))))


end
end CantorSpace.NullPieces.BlockCodes
