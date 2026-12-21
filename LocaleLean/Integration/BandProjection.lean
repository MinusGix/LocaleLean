/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.GeneratedBands

/-! # Projection of a finite law onto an arbitrary band

The singular complement can be removed from every comparison with
an element of the band. Thus projection selects the greatest sublaw
in the band. It commutes with addition, scaling, restriction to an
arbitrary region, and projection onto any other band.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
variable {X : Type*} [SigmaFrame X]
  {μ ν ρ τ : FiniteLaw X} {A B : SigmaSublocale X}
variable {H K : Set (FiniteLaw X)}

theorem band_decomposition (H : Set (FiniteLaw X)) (ν : FiniteLaw X) :
    ∃ ρ ∈ band H, ∃ τ ∈ perp H, ρ + τ = ν := by
  obtain ⟨ρ,τ,f,e,k,s,h⟩ := band_split H ν
  exact ⟨ρ,band_series.mpr ⟨f,k,s⟩,τ,h,e⟩

def proj (H : Set (FiniteLaw X)) (ν : FiniteLaw X) : FiniteLaw X :=
  (band_decomposition H ν).choose

theorem proj_mem (H : Set (FiniteLaw X)) (ν : FiniteLaw X) : proj H ν ∈ band H :=
  (band_decomposition H ν).choose_spec.1

theorem proj_rest (H : Set (FiniteLaw X)) (ν : FiniteLaw X) :
    ∃ τ ∈ perp H, proj H ν + τ = ν := (band_decomposition H ν).choose_spec.2

theorem proj_le (H : Set (FiniteLaw X)) (ν : FiniteLaw X) : proj H ν ≤ ν :=
  le_iff_exists.mpr (by obtain ⟨τ,_,h⟩ := proj_rest H ν; exact ⟨τ,h⟩)

theorem band_remove (a : μ ∈ band H) (b : τ ∈ perp H) (h : μ ≤ ν + τ) : μ ≤ ν :=
  (AC.refl μ).remove (a τ b).symm h

theorem le_proj : ρ ≤ proj H ν ↔ ρ ≤ ν ∧ ρ ∈ band H := by
  refine ⟨fun l => ⟨l.trans (proj_le _ _),perp_down (proj_mem _ _) l⟩,fun ⟨l,a⟩ => ?_⟩
  obtain ⟨τ,b,e⟩ := proj_rest H ν
  exact band_remove a b (l.trans e.ge)

theorem proj_of_sum (a : ρ ∈ band H) (b : τ ∈ perp H) (h : ρ + τ = ν) :
    proj H ν = ρ := by
  subst ν
  exact le_antisymm (band_remove (proj_mem _ _) b (proj_le _ _))
    (le_proj.mpr ⟨le_sum _ _,a⟩)

theorem proj_add (H : Set (FiniteLaw X)) (μ ν : FiniteLaw X) :
    proj H (μ + ν) = proj H μ + proj H ν := by
  obtain ⟨ρ,a,e⟩ := proj_rest H μ
  obtain ⟨τ,b,t⟩ := proj_rest H ν
  exact proj_of_sum (perp_add (proj_mem _ _) (proj_mem _ _)) (perp_add a b)
    (by rw [add_add_add_comm,e,t])

theorem proj_scale (H : Set (FiniteLaw X)) (μ : FiniteLaw X) {r : ℝ≥0∞} (f : r ≠ ∞) :
    proj H (μ.scale r f) = (proj H μ).scale r f := by
  obtain ⟨τ,b,e⟩ := proj_rest H μ
  refine proj_of_sum (perp_ac (proj_mem _ _) ((AC.refl _).scale f))
    (perp_ac b ((AC.refl _).scale f)) ?_
  ext x
  rw [add_apply,scale_apply,scale_apply,← mul_add,← add_apply,e,scale_apply]

theorem proj_part (H : Set (FiniteLaw X)) (μ : FiniteLaw X) (A : SigmaSublocale X) :
    proj H (μ.part A) = (proj H μ).part A := by
  obtain ⟨τ,b,e⟩ := proj_rest H μ
  exact proj_of_sum (perp_down (proj_mem _ _) (part_le _ _)) (perp_down b (part_le _ A))
    (by rw [← part_add,e])

theorem proj_perp (H : Set (FiniteLaw X)) (ν : FiniteLaw X) :
    proj H ν + proj (perp H) ν = ν := by
  obtain ⟨τ,b,e⟩ := proj_rest H ν
  have k := proj_of_sum (le_band (perp H) b) (proj_mem H ν)
    ((add_comm _ _).trans e)
  exact k.symm ▸ e

theorem proj_iff : proj H ν = ν ↔ ν ∈ band H :=
  ⟨fun e => e ▸ proj_mem _ _,fun k => le_antisymm (proj_le _ _) (le_proj.mpr ⟨le_rfl,k⟩)⟩

theorem proj_zero_iff : proj H ν = 0 ↔ ν ∈ perp H := by
  refine ⟨fun e => ?_,fun h => band_zero (proj_mem _ _) (perp_down h (proj_le _ _))⟩
  obtain ⟨τ,b,t⟩ := proj_rest H ν
  rw [e,zero_add] at t
  exact t ▸ b

theorem proj_mono (k : band H ⊆ band K) (l : μ ≤ ν) : proj H μ ≤ proj K ν :=
  le_proj.mpr ⟨(proj_le _ _).trans l,k (proj_mem _ _)⟩

theorem le_proj_proj : ρ ≤ proj H (proj K ν) ↔ ρ ≤ ν ∧ ρ ∈ band K ∧ ρ ∈ band H := by
  rw [le_proj,le_proj,and_assoc]

theorem proj_comm (H K : Set (FiniteLaw X)) (μ : FiniteLaw X) :
    proj H (proj K μ) = proj K (proj H μ) := by
  apply eq_of_forall_le_iff
  intro ρ
  rw [le_proj_proj,le_proj_proj]
  exact and_congr_right' and_comm

theorem proj_inter (H K : Set (FiniteLaw X)) (μ : FiniteLaw X) :
    proj (band H ∩ band K) μ = proj H (proj K μ) := by
  have eq : band (band H ∩ band K) = band H ∩ band K :=
    Set.Subset.antisymm (Set.subset_inter (band_le.mpr Set.inter_subset_left)
      (band_le.mpr Set.inter_subset_right)) (le_band _)
  apply eq_of_forall_le_iff
  intro ρ
  rw [le_proj,eq,Set.mem_inter_iff,le_proj_proj]
  exact and_congr_right' and_comm

end SigmaValuation.FiniteLaw
end
