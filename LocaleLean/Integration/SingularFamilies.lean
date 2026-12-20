/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.GeneratedBands

/-! # Pairwise singular laws and countable selection

Each finite law overlaps only countably many members of a pairwise
singular family. Every band has a pairwise singular generating set,
and it has one generator exactly when all such families are countable.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
variable {X : Type*} [SigmaFrame X]
  {μ ν ρ τ : FiniteLaw X} {A B : SigmaSublocale X}
variable {H K S : Set (FiniteLaw X)}

theorem singular_generators (H : Set (FiniteLaw X)) :
    ∃ S ⊆ band H, (∀ μ ∈ S, μ ≠ 0) ∧ S.Pairwise Singular ∧ band S = band H := by
  let D := {T : Set (FiniteLaw X) |
    T ⊆ band H ∧ (∀ μ ∈ T, μ ≠ 0) ∧ T.Pairwise Singular}
  have ext : ∃ S, Maximal (· ∈ D) S := by
    apply zorn_subset
    intro c sub chain
    refine ⟨⋃₀ c,⟨Set.sUnion_subset fun _ m => (sub m).1,?_,?_⟩,fun _ =>
      Set.subset_sUnion_of_mem⟩
    · rintro μ ⟨t,m,h⟩
      exact (sub m).2.1 μ h
    rintro μ ⟨s,m,a⟩ ν ⟨t,n,b⟩ e
    obtain ⟨u,r,i,j⟩ := chain.directedOn s m t n
    exact (sub r).2.2 (i a) (j b) e
  obtain ⟨S,⟨l,n,a⟩,m⟩ := ext
  refine ⟨S,l,n,a,Set.Subset.antisymm (band_le.mpr l) ?_⟩
  intro ν h
  obtain ⟨ρ,τ,f,e,k,s,t⟩ := band_split S ν
  have z : τ = 0 := by
    by_contra d
    have b : τ ∈ band H :=
      perp_down h (le_iff_exists.mpr ⟨ρ,(add_comm _ _).trans e⟩)
    have u : insert τ S ∈ D := by
      refine ⟨Set.insert_subset b l,?_,Set.pairwise_insert.mpr
        ⟨a,fun μ g _ => ⟨t μ g,(t μ g).symm⟩⟩⟩
      rintro μ (rfl|r)
      · exact d
      exact n _ r
    exact d (t τ (m u (Set.subset_insert _ _) (Set.mem_insert _ _)) τ le_rfl le_rfl)
  rw [z,add_zero] at e
  exact band_series.mpr ⟨_,k,e ▸ s⟩

/-- No estimate involving the sizes of the component laws is needed. -/
theorem countable_overlap (a : S.Pairwise Singular) (μ : FiniteLaw X) :
    {ν ∈ S | ¬ ν.Singular μ}.Countable := by
  obtain ⟨ρ,τ,f,e,k,s,t⟩ := band_split S μ
  obtain ⟨K,l,c,m⟩ := band_countable (band_series.mpr ⟨_,k,s⟩)
  apply c.mono
  rintro ν ⟨b,d⟩
  by_contra n
  have r : ν ∈ perp K := fun u g => a b (l g) (fun h => n (h.symm ▸ g))
  exact d (e ▸ ((m ν r).add (t ν b)).symm)

theorem countable_in_band (c : H.Countable) (l : S ⊆ band H) (a : S.Pairwise Singular) :
    S.Countable := by
  obtain ⟨μ,e⟩ := band_principal c
  rw [e] at l
  apply ((countable_overlap a μ).insert 0).mono
  intro ν h
  by_cases t : ν.Singular μ
  · exact .inl ((mem_band_iff.mp (l h)).eq_zero t)
  exact .inr ⟨h,t⟩

theorem principal_iff_countable :
    (∃ μ, band H = band {μ}) ↔
      ∀ S ⊆ band H, S.Pairwise Singular → S.Countable := by
  constructor
  · rintro ⟨μ,e⟩ S l a
    rw [e] at l
    exact countable_in_band (Set.countable_singleton _) l a
  intro c
  obtain ⟨S,l,_,a,e⟩ := singular_generators H
  rw [← e]
  exact band_principal (c S l a)

theorem select_generators (l : K ⊆ band H) :
    ∃ F : K → Set (FiniteLaw X), (∀ i, F i ⊆ H) ∧ (∀ i, (F i).Countable) ∧
      band K ⊆ band (⋃ i, F i) := by
  choose F a b t using fun i : K => band_countable (l i.property)
  refine ⟨F,a,b,band_le.mpr fun u m => ?_⟩
  exact band_mono (Set.subset_iUnion F (⟨u,m⟩ : K)) (t ⟨u,m⟩)

theorem countable_selection :
    (∃ K ⊆ H, K.Countable ∧ band H = band K) ↔ ∃ μ, band H = band {μ} := by
  constructor
  · rintro ⟨K,_,c,e⟩
    rw [e]
    exact band_principal c
  rintro ⟨μ,e⟩
  obtain ⟨K,l,c,t⟩ := band_countable (show μ ∈ band H from e.symm ▸ le_band {μ} rfl)
  exact ⟨K,l,c,Set.Subset.antisymm (e.le.trans
    (band_le.mpr (Set.singleton_subset_iff.mpr t))) (band_mono l)⟩

end SigmaValuation.FiniteLaw
end
