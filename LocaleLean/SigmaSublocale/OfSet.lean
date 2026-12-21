/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.PullbackSublocale
import LocaleLean.Congruence.Dense
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Separation.Basic

/-! # The σ-sublocale spanned by a set of points

Two opens agree on `ofSet S` when they contain the same points of `S`.
This is the least σ-sublocale containing every point of `S`. The
assignment preserves all unions, and on a T₁ space it embeds the
powerset in the lattice of σ-sublocales.

It does not preserve intersections. Two disjoint dense sets span
sublocales with a nonempty intersection, which then has no points.
See Simpson, *Measure, Randomness, and Sublocales*, Example 4.7.
-/

open TopologicalSpace SigmaCompleteLattice

namespace SigmaSublocale
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem mem_σSup {f : ℕ → Opens X} {x : X} : x ∈ σSup f ↔ ∃ i, x ∈ f i := by
  change x ∈ (⨆ i, f i) ↔ _
  exact Opens.mem_iSup

/-- The sublocale spanned by the points of `S`. -/
def ofSet (S : Set X) : SigmaSublocale (Opens X) where
  rel U V := ∀ x ∈ S, x ∈ U ↔ x ∈ V
  equiv := ⟨fun _ _ _ => Iff.rfl, fun h x hx => (h x hx).symm,
    fun h k x hx => (h x hx).trans (k x hx)⟩
  inf_congr h k x hx := and_congr (h x hx) (k x hx)
  σSup_congr h x hx := by
    rw [mem_σSup, mem_σSup]
    exact exists_congr fun i => h i x hx

theorem ofSet_rel {S : Set X} {U V : Opens X} :
    (ofSet S).rel U V ↔ ∀ x ∈ S, x ∈ U ↔ x ∈ V := Iff.rfl

/-- `ofSet S` is the least sublocale respected by evaluation at every
point of `S`. -/
theorem ofSet_le_iff {S : Set X} {Z : SigmaSublocale (Opens X)} :
    ofSet S ≤ Z ↔ ∀ x ∈ S, ∀ U V, Z.rel U V → (x ∈ U ↔ x ∈ V) :=
  ⟨fun h x hx U V e => h U V e x hx, fun h U V e x hx => h x hx U V e⟩

theorem ofSet_le_iff_singleton {S : Set X} {Z : SigmaSublocale (Opens X)} :
    ofSet S ≤ Z ↔ ∀ x ∈ S, ofSet {x} ≤ Z := by
  simp only [ofSet_le_iff, Set.mem_singleton_iff, forall_eq]

theorem ofSet_mono : Monotone (ofSet (X := X)) :=
  fun _ _ h _ _ e x hx => e x (h hx)

/-- The open neighbourhoods of the sublocale are those of the set. -/
theorem ofSet_le_openSub {S : Set X} {U : Opens X} :
    ofSet S ≤ openSub U ↔ S ⊆ U := by
  constructor
  · intro h x hx
    exact (h ⊤ U (by change ⊤ ⊓ U = U ⊓ U; rw [top_inf_eq, inf_idem]) x hx).mp trivial
  · intro h V W (e : V ⊓ U = W ⊓ U) x hx
    have k : x ∈ V ⊓ U ↔ x ∈ W ⊓ U := by rw [e]
    exact ⟨fun v => (k.mp ⟨v, h hx⟩).1, fun w => (k.mpr ⟨w, h hx⟩).1⟩

/-- An open set, viewed as a set of points, spans its open sublocale. -/
theorem ofSet_open (U : Opens X) : ofSet (U : Set X) = openSub U := by
  refine le_antisymm (ofSet_le_openSub.mpr subset_rfl) fun V W h => ?_
  apply Opens.ext
  ext x
  exact ⟨fun ⟨v, u⟩ => ⟨(h x u).mp v, u⟩, fun ⟨w, u⟩ => ⟨(h x u).mpr w, u⟩⟩

@[simp] theorem ofSet_univ : ofSet (Set.univ : Set X) = ⊤ := by
  simpa using ofSet_open (⊤ : Opens X)

@[simp] theorem ofSet_empty : ofSet (∅ : Set X) = ⊥ := by
  simpa using ofSet_open (⊥ : Opens X)

/-- Arbitrary unions become joins. -/
theorem ofSet_iUnion {ι : Sort*} (S : ι → Set X) :
    ofSet (⋃ i, S i) = ⨆ i, ofSet (S i) := by
  refine le_antisymm ?_ (_root_.iSup_le fun i => ofSet_mono (Set.subset_iUnion S i))
  rw [ofSet_le_iff_singleton]
  intro x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  exact (ofSet_mono (Set.singleton_subset_iff.mpr hi)).trans
    (_root_.le_iSup (fun i => ofSet (S i)) i)

theorem ofSet_union (S T : Set X) : ofSet (S ∪ T) = ofSet S ⊔ ofSet T := by
  refine le_antisymm (fun U V h x hx => ?_) (sup_le (ofSet_mono Set.subset_union_left)
    (ofSet_mono Set.subset_union_right))
  exact hx.elim (h.1 x) (h.2 x)

section T1
variable [T1Space X] {S T : Set X}

/-- On a T₁ space the powerset embeds in the lattice of sublocales. -/
theorem ofSet_le_ofSet : ofSet S ≤ ofSet T ↔ S ⊆ T := by
  refine ⟨fun h x hx => ?_, fun h => ofSet_mono h⟩
  by_contra bad
  let U : Opens X := ⟨{x}ᶜ, isOpen_compl_singleton⟩
  have e : (ofSet T).rel ⊤ U := fun y hy =>
    ⟨fun _ (k : y = x) => bad (k ▸ hy), fun _ => trivial⟩
  exact (h _ _ e x hx).mp trivial rfl

variable (X) in
def ofSetEmbedding : Set X ↪o SigmaSublocale (Opens X) :=
  OrderEmbedding.ofMapLEIff ofSet fun _ _ => ofSet_le_ofSet

/-- The points of an intersection are the common points. Hence the
intersection of sublocales spanned by disjoint sets has no points. -/
theorem singleton_le_inf {x : X} :
    ofSet {x} ≤ ofSet S ⊓ ofSet T ↔ x ∈ S ∩ T := by
  rw [le_inf_iff, ofSet_le_ofSet, ofSet_le_ofSet, Set.singleton_subset_iff,
    Set.singleton_subset_iff]
  rfl

end T1

theorem ofSet_isDense {S : Set X} (h : Dense S) : IsDense (ofSet S) := by
  intro U e
  by_contra ne
  obtain ⟨x, hx⟩ := Opens.ne_bot_iff_nonempty U |>.mp ne
  obtain ⟨y, hy, hs⟩ := h.inter_open_nonempty U U.isOpen ⟨x, hx⟩
  exact (e y hs).mpr hy

/-- Dense sets always overlap as sublocales, even if they are disjoint. -/
theorem ofSet_inf_ne_bot_of_dense [Nonempty X] {S T : Set X} (hS : Dense S) (hT : Dense T) :
    ofSet S ⊓ ofSet T ≠ ⊥ := by
  intro h
  have l : densestSub ≤ (⊥ : SigmaSublocale (Opens X)) :=
    h ▸ le_inf (le_densestSub (ofSet_isDense hS)) (le_densestSub (ofSet_isDense hT))
  have e : (⊤ : Opens X) = ⊥ := densestSub_isDense ⊤ (l _ _ trivial)
  obtain ⟨x⟩ := ‹Nonempty X›
  exact (e ▸ (trivial : x ∈ (⊤ : Opens X)) : x ∈ (⊥ : Opens X))

/-- Inverse image of opens along a continuous map. -/
def comapHom (f : C(X, Y)) : Opens Y →σ Opens X :=
  SigmaFrameHom.ofFrameHom (Opens.comap f)

@[simp] theorem mem_comapHom {f : C(X, Y)} {U : Opens Y} {x : X} :
    x ∈ comapHom f U ↔ f x ∈ U := Iff.rfl

/-- For a homeomorphism the two notions of inverse image agree. -/
theorem pullback_ofSet (e : X ≃ₜ Y) (S : Set Y) :
    pullback (comapHom (e : C(X, Y))) (ofSet S) = ofSet (e ⁻¹' S) := by
  apply le_antisymm
  · intro U V h
    let f := comapHom (e : C(X, Y))
    have back (W : Opens X) : f (comapHom (e.symm : C(Y, X)) W) = W := by
      apply Opens.ext
      ext x
      change e.symm (e x) ∈ W ↔ x ∈ W
      rw [e.symm_apply_apply]
    rw [← back U, ← back V]
    apply pullback_of_rel
    intro y hy
    change e.symm y ∈ U ↔ e.symm y ∈ V
    exact h _ (by change e (e.symm y) ∈ S; rwa [e.apply_symm_apply])
  · exact le_pullback_of_forall _ _ _ fun U V h x hx => h (e x) hx

end SigmaSublocale
