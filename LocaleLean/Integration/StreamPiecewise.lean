/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.StreamPatches

/-! # A classical piecewise continuity criterion for all coframe maps

A stream map is admissible exactly when it is continuous on countably
many relatively closed pieces of a conull Gδ and takes closed null
sets to null sets by inverse image. One need not assume that these
inverse images belong to the smaller closed-null ideal.
-/

namespace CantorSpace.ClosedNull
open TopologicalSpace MeasureTheory Filter NoAlarm NullPieces SigmaSublocale
noncomputable section
local notation "Ω" => ℕ → Bool
local notation "V" => Opens Ω
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale RandomOpens
local notation "m" => cantorMeasure
local notation "μ" => randomValuation
variable {f g : (ℕ → Bool) → (ℕ → Bool)} {F : L → L} {S A : Set Ω}

theorem PiecewiseOffSmall.closed_preimage (p : PiecewiseOffSmall f) (a : IsClosed A) :
    ∃ K : ℕ → Set Ω, (∀ i, IsClosed (K i)) ∧ f ⁻¹' A =ᶠ[large] ⋃ i, K i := by
  obtain ⟨D,d,C,c,r,t⟩ := p
  choose U o e using fun i => continuousOn_iff'.mp (t i) _ a.isOpen_compl
  refine ⟨fun i => C i ∩ (U i)ᶜ,fun i => (c i).inter (o i).isClosed_compl,
    eventuallyEqSet_iff.mpr ?_⟩
  filter_upwards [d] with x hx
  have k (i) (b : x ∈ C i) : f x ∈ A ↔ x ∉ U i := by
    have w := Set.ext_iff.mp (e i) x
    simp only [Set.mem_inter_iff,Set.mem_preimage,Set.mem_compl_iff,hx,b,and_true] at w
    exact (not_not.symm.trans (not_congr w))
  constructor
  · intro mem
    obtain ⟨i,b⟩ := Set.mem_iUnion.mp (r hx)
    exact Set.mem_iUnion.mpr ⟨i,b,(k i b).mp mem⟩
  intro h
  obtain ⟨i,b,j⟩ := Set.mem_iUnion.mp h
  exact (k i b).mpr j

def ClosedNonsingular (f : Ω → Ω) :=
  ∀ K : Set Ω, IsClosed K → m K = 0 → m (f ⁻¹' K) = 0

theorem PiecewiseOffSmall.admissible (p : PiecewiseOffSmall f) (ns : ClosedNonsingular f) :
    Admissible f := by
  have pulls (A : Set Ω) (a : IsClosed A) (z : m A = 0) : Small (f ⁻¹' A) := by
    obtain ⟨K,c,e⟩ := p.closed_preimage a
    have n : m (⋃ i, K i) = 0 := (measure_congr (e.symm.filter_mono ae_le_large)).trans (ns A a z)
    have r : Small (⋃ i, K i) := Small.iUnion (fun i =>
      Small.of_closed (c i) (measure_mono_null (Set.subset_iUnion _ i) n))
    exact (r.union ((subset_iff_small _ _).mp e.subset)).mono
      (fun _ h => or_iff_not_imp_left.mpr fun b => ⟨h,b⟩)
  constructor
  · intro B h
    obtain ⟨K,c,r⟩ := (show Small Bᶜ from h)
    change Small (f ⁻¹' B)ᶜ
    rw [← Set.preimage_compl]
    apply Small.mono _ (Set.preimage_mono r)
    rw [Set.preimage_iUnion]
    exact Small.iUnion fun i => pulls _ (c i).1 (c i).2
  intro U
  obtain ⟨K,c,e⟩ := p.closed_preimage U.isOpen.isClosed_compl
  refine ⟨(⋃ i, K i)ᶜ,?_,?_⟩
  · rw [Set.compl_iUnion]
    exact IsGδ.iInter fun i => (c i).isOpen_compl.isGδ
  simpa only [Set.preimage_compl,compl_compl] using e.compl

theorem piecewise_iff (f : Ω → Ω) :
    Admissible f ↔ PiecewiseOffSmall f ∧ ClosedNonsingular f :=
  ⟨fun h => ⟨h.pulls.piecewise,fun _ _ z => h.pulls.preimage_null z⟩,
    fun h => h.1.admissible h.2⟩

theorem coframe_map_iff (f : Ω → Ω) :
    (∃! F : L → L, Pulls f F) ↔ PiecewiseOffSmall f ∧ Tendsto f (ae m) (ae m) := by
  rw [← admissible_iff]
  refine ⟨fun h => ⟨h.pulls.piecewise,h.nonsingular⟩,fun h => h.1.admissible ?_⟩
  intro K _ z
  have k : Kᶜ ∈ ae m := mem_ae_iff.mpr (by rwa [compl_compl])
  simpa using mem_ae_iff.mp (show (f ⁻¹' K)ᶜ ∈ ae m from h.2 k)

theorem piecewise_gdelta (f : Ω → Ω) :
    PiecewiseOffSmall f ↔ ∃ D : Set Ω, IsGδ D ∧ m Dᶜ = 0 ∧
      ∃ C : ℕ → Set Ω, (∀ i, IsClosed (C i)) ∧ D ⊆ ⋃ i, C i ∧
        ∀ i, ContinuousOn f (D ∩ C i) := by
  constructor
  · rintro ⟨S,s,C,c,r,t⟩
    obtain ⟨D,l,g,n⟩ := (large_iff S).mp s
    exact ⟨D,g,n,C,c,l.trans r,fun i => (t i).mono (Set.inter_subset_inter_left _ l)⟩
  rintro ⟨D,g,n,C,c,r,t⟩
  exact ⟨D,(large_iff D).mpr ⟨D,Set.Subset.rfl,g,n⟩,C,c,r,t⟩

end
end CantorSpace.ClosedNull
