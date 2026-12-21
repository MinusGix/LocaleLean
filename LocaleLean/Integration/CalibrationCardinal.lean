/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.SingularFamilies
import LocaleLean.Integration.SharpCalibration

/-! # The least possible size of a calibration

Apart from the zero cone, there is either one control law or an
uncountable pairwise singular total family. In the second case its
cardinality is both the largest size of a pairwise singular family
and the least size of a family determining all prices.
-/

open Cardinal
open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
variable {X : Type*} [SigmaFrame X]
  {μ ν ρ τ : FiniteLaw X} {A B : SigmaSublocale X}
variable {S H : Set (FiniteLaw X)}

theorem band_all (X : Type*) [SigmaFrame X] :
    band (Set.univ : Set (FiniteLaw X)) = Set.univ :=
  Set.Subset.antisymm (Set.subset_univ _) (le_band _)

theorem total_empty : Total (∅ : Set (FiniteLaw X)) ↔ ∀ ν : FiniteLaw X, ν = 0 :=
  ⟨fun h ν => h ν (by simp),fun h ν _ => h ν⟩

theorem Total.one (h : Total H) (c : H.Countable) : ∃ μ : FiniteLaw X, μ.Controls := by
  obtain ⟨μ,e⟩ := band_principal c
  exact ⟨μ,total_singleton.mp (total_iff_band.mpr (e.symm.trans (total_iff_band.mp h)))⟩

theorem controls_iff_countable :
    (∃ μ : FiniteLaw X, μ.Controls) ↔
      ∀ S : Set (FiniteLaw X), S.Pairwise Singular → S.Countable := by
  rw [← show (∃ μ : FiniteLaw X, band Set.univ = band {μ}) ↔
      (∃ μ : FiniteLaw X, μ.Controls) by
        simp only [band_all,eq_comm (a := Set.univ),← total_iff_band,total_singleton],
    principal_iff_countable,band_all]
  simp

theorem controls_iff_countably_rigid :
    (∃ μ : FiniteLaw X, μ.Controls) ↔
      ∃ H : Set (FiniteLaw X), H.Countable ∧ Rigid H := by
  refine ⟨fun ⟨μ,k⟩ => ⟨{μ},Set.countable_singleton _,controls_iff_rigid.mp k⟩,?_⟩
  exact fun ⟨_,c,h⟩ => (rigid_iff.mp h).one c

theorem countable_subcalibration (h : Total H) :
    (∃ K ⊆ H, K.Countable ∧ Total K) ↔ ∃ μ : FiniteLaw X, μ.Controls := by
  simp only [← total_singleton,total_iff_band]
  simpa only [total_iff_band.mp h,eq_comm (a := Set.univ)] using (countable_selection (H := H))

theorem Total.cardinal_bound (h : Total H) (a : S.Pairwise Singular)
    (z : ∀ ν ∈ S, ν ≠ 0) : #S ≤ #H * ℵ₀ := by
  let f := fun μ : H => {ν ∈ S | ¬ ν.Singular μ.val}
  have l : S ⊆ ⋃ u, f u := by
    intro ν b
    by_contra n
    exact z ν b (h ν fun μ m => Classical.byContradiction fun k =>
      n (Set.mem_iUnion.mpr ⟨⟨μ,m⟩,b,k⟩))
  apply (mk_le_mk_of_subset l).trans
  have c : (⨆ i, #(f i)) ≤ ℵ₀ := ciSup_le' fun i =>
    mk_le_aleph0_iff.mpr (countable_overlap a i.val).to_subtype
  exact (mk_iUnion_le f).trans (mul_le_mul_right c _)

theorem Total.bound (h : Total H) (a : S.Pairwise Singular)
    (n : ¬ H.Countable) : #S ≤ #H := by
  let T := S \ {0}
  have t := h.cardinal_bound (a.mono (show T ⊆ S from Set.sdiff_subset))
    (fun _ m => m.2)
  have k : ℵ₀ ≤ #H := le_of_not_ge fun l =>
    n (Set.countable_coe_iff.mp (mk_le_aleph0_iff.mp l))
  have l : S ⊆ insert 0 T := fun ν b => by
    by_cases e : ν = 0
    · exact .inl e
    exact .inr ⟨b,e⟩
  refine (mk_le_mk_of_subset l).trans ?_
  rw [mul_aleph0_eq k] at t
  rw [← Set.singleton_union]
  exact (mk_union_le _ _).trans ((add_le_add
    (by rw [mk_singleton]; exact one_le_aleph0.trans k) t).trans_eq (add_eq_self k))

theorem optimal_uncountable (n : ¬ ∃ μ : FiniteLaw X, μ.Controls) :
    ∃ S : Set (FiniteLaw X), S.Pairwise Singular ∧ ¬ S.Countable ∧ Rigid S ∧
      (∀ H : Set (FiniteLaw X), Rigid H → #S ≤ #H) ∧
      (∀ T : Set (FiniteLaw X), T.Pairwise Singular → #T ≤ #S) := by
  obtain ⟨S,_,_,p,e⟩ := singular_generators (Set.univ : Set (FiniteLaw X))
  have t := total_iff_band.mpr (e.trans (band_all X))
  have u : ¬ S.Countable := fun c => n (t.one c)
  exact ⟨S,p,u,rigid_iff.mpr t,fun H b =>
    (rigid_iff.mp b).bound p (fun c => n ((rigid_iff.mp b).one c)),fun _ a => t.bound a u⟩

end SigmaValuation.FiniteLaw
end
