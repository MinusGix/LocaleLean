/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PriceLayers
import LocaleLean.Integration.CountableCoverElements
import LocaleLean.Integration.RegularKernel
import LocaleLean.Integration.ClopenCuts
import LocaleLean.SigmaSublocale.KernelPresentation

/-! # Preserving regular regions under a small removal

On a closed part, retaining a dense part of each regular region is
a collection of strict price inequalities. Adding a clopen to the
removed open preserves all the corresponding density requirements.
-/

open Order SigmaCompleteLattice SigmaValuation SigmaSublocale LocaleLean.Integration
open scoped ENNReal
noncomputable section
namespace SigmaValuation.RegularAvoidance
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X} [μ.IsFiniteValuation]
  (f : Random.IsFaithful μ) (g : ClopenGenerated X)
  (a : ∀ Y : SigmaSublocale X, ¬ IsAtom Y) (b : SigmaFrame.HasCountableBasis X)
local notation "L" => SigmaSublocale X
local notation "D" => (fun u : X => clearCongr (SigmaIdeal.principal u))

theorem clear_iff (u : X) (R : L) :
    D u ≤ R ↔ ∀ x, R ⊓ openSub x ≤ openSub u → x ≤ u := by
  rw [clear_principal_le_iff]
  apply forall_congr'
  intro x
  rw [rel_iff_restrictions,openSub_sup,inf_sup_left,eq_comm,sup_eq_left,
    le_inf_iff,and_iff_right inf_le_left]

theorem clear_extend {u c : X} {R : L} (h : D u ≤ R) (k : IsComplemented c) :
    D (u ⊔ c) ≤ R := by
  obtain ⟨d,t⟩ := k
  apply (clear_iff _ _).mpr
  intro x l
  apply t.symm.le_sup_right_iff_inf_left_le.mpr
  apply (clear_iff _ _).mp h
  rw [openSub_inf,← inf_assoc]
  have s : IsCompl (openSub c) (openSub d) :=
    IsCompl.of_eq (by rw [← openSub_inf,t.inf_eq_bot,openSub_bot])
      (by rw [← openSub_sup,t.sup_eq_top,openSub_top])
  exact s.symm.le_sup_right_iff_inf_left_le.mp ((openSub_sup u c) ▸ l :
    R ⊓ openSub x ≤ openSub u ⊔ openSub c)

theorem clear_open_iff (u v : X) : D u ≤ openSub v ↔ ∀ x, x ⊓ v ≤ u → x ≤ u := by
  rw [clear_iff]
  simp only [← openSub_inf,openSub_le_openSub_iff,inf_comm v]

theorem clear_bot_iff (v : X) : D v ≤ (⊥ : L) ↔ v = ⊤ := by
  rw [← openSub_bot,clear_open_iff]
  exact ⟨fun h => top_unique (h _ (by rw [inf_bot_eq]; exact bot_le)),fun h _ _ => h ▸ le_top⟩

include f g in
theorem gap {R : L} (k : ￢￢R = R) (u x : X)
    (n : ¬ R ⊓ openSub x ≤ openSub u) :
    μ u < μ.outerSub (openSub u ⊔ R ⊓ openSub x) := by
  rw [← μ.outerSub_openSub]
  refine lt_of_le_of_ne (μ.outerSub_mono le_sup_left) fun e => n ?_
  have fit := Conditioning.fitted_of_clopens g
  have z := (μ.outer_eq_iff_cuts fit le_sup_left).mp e.symm u le_rfl
  have r := (Random.null_iff_rare μ fit f _).mp z
  apply (openSub_isCompl_closedSub x).le_sup_right_iff_inf_left_le.mp
  rw [← k]
  refine le_trans ((basis_regions X).regular_le.mpr ?_) hnot_hnot_le
  intro W l c
  apply (openSub_isCompl_closedSub x).le_sup_right_iff_inf_left_le.mpr
  apply (openSub_isCompl_closedSub u).le_left_iff.mpr
  apply disjoint_iff.mpr
  exact (basis_regions X).rare_iff.mp r _
    (inf_le_inf (le_sup_of_le_right (inf_le_inf_right _ l)) le_rfl)
    ((c.inf ⟨_,openSub_isCompl_closedSub x⟩).inf ⟨_,closedSub_isCompl_openSub u⟩)

include f g a in
theorem small_hit (u x : X) {r : ℝ} (p : 0 < r) :
    ∃ w : Clopen X, (μ w.elt).toReal < r ∧ (¬ x ≤ u → ¬ x ⊓ w.elt ≤ u) := by
  obtain ⟨c,s,t⟩ := ClopenCuts.cheap_cover f g a p
  by_cases l : x ≤ u
  · exact ⟨_,s 0,fun h => (h l).elim⟩
  have h : ∃ i, ¬ x ⊓ (c i).elt ≤ u := by
    by_contra! e
    apply l
    have d := σSup_le _ _ e
    rwa [← SigmaFrame.inf_σSup_eq,t,inf_top_eq] at d
  obtain ⟨i,n⟩ := h
  exact ⟨_,s i,fun _ => n⟩

end SigmaValuation.RegularAvoidance
end
