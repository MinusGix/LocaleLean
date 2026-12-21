/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.MixtureContinuity

/-! # The countably closed faces are exactly the bands of probabilities

Disjointness is the absence of a common descendant under the relation
read from countable faces. Orthogonality followed by orthogonality
again generates the smallest countably closed face containing a family.
The construction on an arbitrary σ-frame needs no control measure.
-/

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice NullMixtures
noncomputable section


namespace NullMixtures
variable {D : Type*}

/-- No probability is dominated by both. -/
def Apart (m : D → D → D) (p q : D) :=
  ¬ ∃ r, Dominated m r p ∧ Dominated m r q

def orth (m : D → D → D) (W : Set D) := {q | ∀ p ∈ W, Apart m q p}

end NullMixtures

namespace ProbabilityLaw
open FiniteLaw
variable {X : Type*} [SigmaFrame X] {p q r : ProbabilityLaw X}
  {W : Set (ProbabilityLaw X)} {μ ν : FiniteLaw X}
variable {H : Set (FiniteLaw X)}

theorem apart_iff : Apart mix p q ↔ p.finite.Singular q.finite := by
  constructor
  · intro k μ l u
    by_contra e
    have a := (normalized_ac e).1
    exact k ⟨normalized μ e,ac_iff_dominated.mp (a.trans (AC.of_le l)),
      ac_iff_dominated.mp (a.trans (AC.of_le u))⟩
  rintro k ⟨r,l,t⟩
  exact r.nonzero ((ac_of_dominated t).eq_zero (k.symm.of_ac (ac_of_dominated l)).symm)

theorem face_perp (H : Set (FiniteLaw X)) :
    CountableFace mix (finite ⁻¹' perp H) where
  split p q := by
    have l : p.finite.AC (mix p q).finite :=
      fun A z => (((price_face A).split p q).mp z).1
    have t : q.finite.AC (mix p q).finite :=
      fun A z => (((price_face A).split p q).mp z).2
    refine ⟨fun k => ⟨perp_ac k l,perp_ac k t⟩,fun ⟨a,b⟩ => ?_⟩
    refine perp_ac (perp_add a b) fun A z => ?_
    rw [price_mix,← price_add,z,mul_zero]
  limit f r c k := by
    rw [series_unique f c]
    change (series f 0).finite ∈ perp H
    exact perp_ac ((perp_combine (finite ∘ f)).mpr k)
      fun A z => (null_series f A).mpr ((combine_null (finite ∘ f) A).mp z)

theorem orth_eq (W : Set (ProbabilityLaw X)) :
    orth mix W = finite ⁻¹' perp (finite '' W) := by
  ext q
  simp only [orth,Set.mem_ofPred_eq,apart_iff,Set.mem_preimage,perp,Set.forall_mem_image]

theorem double_orth (W : Set (ProbabilityLaw X)) :
    orth mix (orth mix W) = finite ⁻¹' band (finite '' W) := by
  rw [orth_eq,orth_eq]
  ext q
  refine ⟨fun k ν h => ?_,fun k => perp_anti (Set.image_preimage_subset _ _) k⟩
  by_cases z : ν = 0
  · rw [z]
    exact (singular_zero _).symm
  have a : normalized ν z ∈ finite ⁻¹' perp (finite '' W) := perp_ac h (normalized_ac z).1
  exact (k _ (Set.mem_image_of_mem _ a)).of_ac (normalized_ac z).2

/-- A single fair series from the generators dominates any probability
in the band, even when the generators form an uncountable family. -/
theorem band_iff_series :
    q.finite ∈ band (finite '' W) ↔
      ∃ f : ℕ → ProbabilityLaw X, (∀ n, f n ∈ W) ∧ q.finite.AC (series f 0).finite := by
  constructor
  · intro h
    obtain ⟨K,l,c,m⟩ := band_countable h
    have ne : (finite ⁻¹' K).Nonempty := by
      by_contra e
      exact q.nonzero (band_zero m (fun μ a => by
        obtain ⟨p,_,rfl⟩ := l a
        exact (e ⟨p,a⟩).elim))
    obtain ⟨f,t⟩ := (c.preimage finite_injective).exists_eq_range ne
    have b (i) : f i ∈ W := by
      have a : f i ∈ finite ⁻¹' K := t.symm ▸ Set.mem_range_self _
      obtain ⟨p,k,e⟩ := l a
      exact finite_injective e ▸ k
    refine ⟨f,b,mem_band_iff.mp ((band_le (H := K) (K := {(series f 0).finite})).mpr ?_ m)⟩
    intro μ a
    obtain ⟨p,_,rfl⟩ := l a
    obtain ⟨i,rfl⟩ := (Set.ext_iff.mp t p).mp a
    exact mem_band_iff.mpr fun A z => (null_series f A).mp z i
  rintro ⟨f,t,a⟩
  have c := face_perp (perp (finite '' W))
  exact perp_ac (c.limit f _ (series_chain f) fun i =>
    le_band _ (Set.mem_image_of_mem finite (t i))) a

theorem face_iff_band :
    CountableFace mix W ↔ W = finite ⁻¹' band (finite '' W) := by
  refine ⟨fun k => Set.Subset.antisymm (fun p a =>
    le_band _ (Set.mem_image_of_mem _ a)) ?_,fun e => ?_⟩
  · intro p h
    obtain ⟨f,t,a⟩ := band_iff_series.mp h
    exact ac_iff_dominated.mp a _ k (k.limit _ _ (series_chain f) t)
  rw [e]
  exact face_perp _

theorem face_iff_orth : CountableFace mix W ↔ W = orth mix (orth mix W) := by
  rw [double_orth,face_iff_band]

theorem face_orth (W : Set (ProbabilityLaw X)) : CountableFace mix (orth mix W) := by
  rw [orth_eq]
  exact face_perp _

theorem face_hull (W : Set (ProbabilityLaw X)) :
    IsLeast {V | W ⊆ V ∧ CountableFace mix V} (orth mix (orth mix W)) := by
  rw [double_orth]
  refine ⟨⟨fun p a => le_band _ (Set.mem_image_of_mem _ a),face_perp _⟩,?_⟩
  intro V k
  exact (Set.preimage_mono (band_mono (Set.image_mono k.1))).trans
    (face_iff_band.mp k.2).ge

end ProbabilityLaw
end
