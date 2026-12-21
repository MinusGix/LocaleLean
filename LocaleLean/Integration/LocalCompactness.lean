/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.ObserverFrame
import LocaleLean.Integration.IdealPromotion

/-! # Increasing covers and local compactness

The frame condition is continuity of the lattice of opens in the sense
of Picado and Pultr VII.5. We phrase it using least upper bounds to avoid
choosing a second countable join operation. A countable basis suffices
to construct all the joins.
-/

namespace LocaleLean.Integration.Certification
open SigmaCompleteLattice CountableSubcoverProperty
noncomputable section
universe u v

variable {X : Type u} {Y : Type v} [SigmaFrame X] [SigmaFrame Y]

/-- The directed way-below relation. -/
def WayBelow (W U : X) : Prop :=
  ∀ S : Set X, S.Nonempty → DirectedOn (· ≤ ·) S →
    ∀ Z, IsLUB S Z → U ≤ Z → ∃ V ∈ S, W ≤ V

/-- Continuity of the lattice of opens. -/
def LocallyCompact (X : Type u) [SigmaFrame X] : Prop :=
  ∀ U : X, IsLUB {W | WayBelow W U} U

def IncreasingPromotion (X : Type u) [SigmaFrame X] : Prop :=
  ∀ U : ℕ → ℕ → X, (∀ k, Monotone (U k)) → (∀ k, σSup (U k) = ⊤) →
    Common (fun k => Supports (U k))

theorem HasBasis.countable_join (base : HasBasis X) (S : Set X) :
    ∃ U : ℕ → X, (∀ i, U i ∈ S ∨ U i = ⊥) ∧ ∀ x ∈ S, x ≤ σSup U := by
  classical
  obtain ⟨B, detect⟩ := base
  have aux (i : ℕ) : ∃ V, (V ∈ S ∨ V = ⊥) ∧ (∀ x ∈ S, B i ≤ x → B i ≤ V) := by
    by_cases h : ∃ x ∈ S, B i ≤ x
    · obtain ⟨x, hx, le⟩ := h
      exact ⟨x, .inl hx, fun _ _ _ => le⟩
    exact ⟨⊥, .inr rfl, fun x hx le => (h ⟨x, hx, le⟩).elim⟩
  choose U mem sub using aux
  refine ⟨U, mem, fun x hx => ?_⟩
  by_contra bad
  obtain ⟨i, hit, miss⟩ := detect x _ bad
  exact miss ((sub i x hx hit).trans (le_σSup U i))

@[instance_reducible]
def HasBasis.subcover (base : HasBasis X) : CountableSubcoverProperty X where
  subcover S := (base.countable_join S).choose
  subcover_mem_or_bot S := (base.countable_join S).choose_spec.1
  le_σSup_subcover S := (base.countable_join S).choose_spec.2

theorem HasBasis.image (base : HasBasis X) (p : X →σ Y) (onto : Function.Surjective p) :
    HasBasis Y := by
  classical
  obtain ⟨B, detect⟩ := base
  refine ⟨fun n => p (B n), fun V W bad => ?_⟩
  obtain ⟨U, rfl⟩ := onto V
  let f (i : ℕ) := if B i ≤ U then B i else ⊥
  have sub : U ≤ σSup f := by
    by_contra h
    obtain ⟨i, le, out⟩ := detect _ _ h
    exact out ((show B i = f i from (ite_eq_left le).symm).le.trans (le_σSup f i))
  by_contra! h
  apply bad
  refine (p.monotone sub).trans ?_
  rw [p.map_σSup]
  apply σSup_le
  intro i
  unfold f
  split
  next le => exact h i (p.monotone le)
  rw [p.map_bot]
  exact bot_le

theorem regular_image [IsRegularσFrame X] (p : X →σ Y) (onto : Function.Surjective p) :
    IsRegularσFrame Y := by
  constructor
  intro V
  obtain ⟨U, rfl⟩ := onto V
  obtain ⟨W, below, eq⟩ := IsRegularσFrame.exists_rather_below U
  refine ⟨fun n => p (W n), fun n => ?_, by rw [eq, p.map_σSup]⟩
  obtain ⟨Z, d, c⟩ := below n
  exact ⟨p Z, by rw [← p.map_inf, d, p.map_bot], by rw [← p.map_sup, c, p.map_top]⟩

theorem wayBelow_iff [CountableSubcoverProperty X] {W U : X} :
    WayBelow W U ↔ ∀ f : ℕ → X, Monotone f → U ≤ σSup f → Supports f W := by
  constructor
  · intro h f mono le
    have dir : DirectedOn (· ≤ ·) (Set.range f) := by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact ⟨_, Set.mem_range_self (max i j), mono (le_max_left i j), mono (le_max_right i j)⟩
    have lub : IsLUB (Set.range f) (σSup f) := by
      refine ⟨?_, fun _ up => σSup_le _ _ (fun i => up (Set.mem_range_self i))⟩
      rintro _ ⟨i, rfl⟩
      exact le_σSup f i
    obtain ⟨_, ⟨i, rfl⟩, sub⟩ := h _ (Set.range_nonempty f) dir _ lub le
    exact ⟨i, sub⟩
  intro h S ne dir Z lub le
  obtain ⟨f, mono, mem, sub⟩ := dir.exists_ascending_dominating ne (subcover_mem_or_bot S)
  have bound : U ≤ σSup f := le.trans (lub.2 fun x hx =>
    (le_σSup_subcover S x hx).trans (σSup_le_σSup sub))
  obtain ⟨i, l⟩ := h f mono bound
  exact ⟨_, mem i, l⟩

theorem WayBelow.le [CountableSubcoverProperty X] {W U : X} (h : WayBelow W U) : W ≤ U := by
  obtain ⟨_, le⟩ := wayBelow_iff.mp h (fun _ => U) monotone_const (σSup_const U).ge
  exact le

theorem WayBelow.inf [CountableSubcoverProperty X] {W V U : X} (h : WayBelow W ⊤)
    (rb : RatherBelow V U) : WayBelow (W ⊓ V) U := by
  obtain ⟨Z, dis, c⟩ := rb
  rw [wayBelow_iff] at h ⊢
  intro f mono le
  obtain ⟨n, sub⟩ := h (fun i => f i ⊔ Z) (fun _ _ l => sup_le_sup_right (mono l) _) (by
    rw [← σSup_sup_eq]; exact c.ge.trans (sup_le_sup_right le _))
  exact ⟨n, Disjoint.left_le_of_le_sup_right (inf_le_left.trans sub)
    ((disjoint_iff.mpr dis).mono_left inf_le_right)⟩

theorem local_of_cover [CountableSubcoverProperty X] [IsRegularσFrame X]
    {W : ℕ → X} (full : σSup W = ⊤) (compact : ∀ i, WayBelow (W i) ⊤) :
    LocallyCompact X := by
  refine fun U => ⟨fun _ h => WayBelow.le h, fun Z bound => ?_⟩
  obtain ⟨V, below, eq⟩ := IsRegularσFrame.exists_rather_below U
  conv_lhs => rw [eq, ← top_inf_eq (σSup V), ← full, SigmaFrame.σSup_inf_eq]
  apply σSup_le
  intro i
  rw [SigmaFrame.inf_σSup_eq]
  exact σSup_le _ _ fun j => bound ((compact i).inf (below j))

theorem LocallyCompact.cover [CountableSubcoverProperty X] (h : LocallyCompact X) :
    ∃ W : ℕ → X, σSup W = ⊤ ∧ ∀ i, WayBelow (W i) ⊤ := by
  let S := {W : X | WayBelow W ⊤}
  refine ⟨subcover S, top_unique ((h ⊤).2 fun V mem => le_σSup_subcover S V mem),
    fun i => ?_⟩
  rcases subcover_mem_or_bot S i with ok | e
  · exact ok
  rw [e, wayBelow_iff]
  exact fun _ _ _ => ⟨0, bot_le⟩

theorem LocallyCompact.promotes [CountableSubcoverProperty X] (h : LocallyCompact X) :
    IncreasingPromotion X := by
  obtain ⟨W, full, compact⟩ := h.cover
  intro U mono cov
  exact ⟨W, full, fun i k => wayBelow_iff.mp (compact i) _ (mono k) (cov k).ge⟩

/-- For regular countably based σ-frames, whole-space promotion is
exactly local compactness. -/
theorem promotion_iff_locallyCompact [IsRegularσFrame X] (base : HasBasis X) :
    IncreasingPromotion X ↔ LocallyCompact X := by
  let _ := base.subcover
  refine ⟨fun h => ?_, LocallyCompact.promotes⟩
  obtain ⟨W, full, good⟩ := (increasing_iff base).mp h
  exact local_of_cover full fun i => wayBelow_iff.mpr fun U mono le =>
    good i U mono (top_unique le)

theorem ideal_iff_locallyCompact [IsRegularσFrame X] {B : Type u} [SigmaFrame B] {b : X →σ B}
    (inj : Function.Injective b) (base : HasBasis X) :
    EventTask.IdealPromotionAt b ⊤ ↔ LocallyCompact X := by
  rw [EventTask.idealPromotion_iff, EventTask.increasingAt_top inj]
  exact promotion_iff_locallyCompact base

end
end LocaleLean.Integration.Certification
