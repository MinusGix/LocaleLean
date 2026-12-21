/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.StreamLaws

/-! # Recognizing tests from two price functions

These definitions use only a complete lattice and prices of its
complemented elements. They make no reference to an observable family.
-/

namespace Order.Likelihood
open scoped ENNReal

variable {L K : Type*} [CompleteLattice L] [CompleteLattice K]
    (p q : L → ℝ≥0∞)

/-- Ratios are confined to [a,b] on every complemented part of A. -/
def Band (a b : ℝ≥0∞) (A : L) : Prop :=
  ∀ B ≤ A, IsComplemented B → a * p B ≤ q B ∧ q B ≤ b * p B

/-- A value belongs to the spectrum if arbitrarily narrow bands around
it can be enforced on a whole nonempty complemented subregion. -/
def spectrum (Z : L) : Set ℝ≥0∞ :=
  {t | 0 < t ∧ t < ⊤ ∧ ∀ a b, a < t → t < b →
    ∃ A ≤ Z, A ≠ ⊥ ∧ IsComplemented A ∧ Band p q a b A}

/-- Each side of a complemented split is recognizable by its price spectrum. -/
def Split (Z : L) : Prop :=
  ∃ W, IsCompl Z W ∧ Disjoint (spectrum p q Z) (spectrum p q W)

/-- Close the recognizable tests under countable joins. -/
def Observable (Z : L) : Prop :=
  ∃ f : ℕ → L, (∀ i, Split p q (f i)) ∧ (⨆ i, f i) = Z

variable {p q} {r s : K → ℝ≥0∞} (e : L ≃o K)
    (h : ∀ B, IsComplemented B → p B = r (e B))
    (k : ∀ B, IsComplemented B → q B = s (e B))
include h k

theorem band_map (a b : ℝ≥0∞) (A : L) :
    Band p q a b A ↔ Band r s a b (e A) := by
  have c (B) : IsComplemented B ↔ IsComplemented (e B) := by
    constructor
    · rintro ⟨C,u⟩
      exact ⟨_,e.isCompl_iff.mp u⟩
    rintro ⟨C,u⟩
    obtain ⟨D,rfl⟩ := e.surjective C
    exact ⟨_,e.isCompl_iff.mpr u⟩
  constructor
  · intro u B le comp
    obtain ⟨C,rfl⟩ := e.surjective B
    have good := (c _).mpr comp
    rw [← h _ good,← k _ good]
    exact u _ (e.le_iff_le.mp le) good
  intro u B le comp
  rw [h _ comp,k _ comp]
  exact u _ (e.monotone le) ((c _).mp comp)

theorem spectrum_map (Z : L) : spectrum p q Z = spectrum r s (e Z) := by
  ext t
  refine and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun a => forall_congr' fun b => imp_congr_right fun _ =>
      imp_congr_right fun _ => ?_
  constructor
  · rintro ⟨A,le,nz,⟨D,c⟩,bd⟩
    exact ⟨_,e.monotone le,fun eq => nz (e.injective (eq.trans e.map_bot.symm)),
      ⟨_,e.isCompl_iff.mp c⟩,(band_map e h k a b A).mp bd⟩
  rintro ⟨A,le,nz,⟨D,c⟩,bd⟩
  obtain ⟨B,rfl⟩ := e.surjective A
  obtain ⟨C,rfl⟩ := e.surjective D
  exact ⟨_,e.le_iff_le.mp le,fun eq => nz (eq.symm ▸ e.map_bot),
    ⟨_,e.isCompl_iff.mpr c⟩,(band_map e h k a b B).mpr bd⟩

theorem split_map (Z : L) : Split p q Z ↔ Split r s (e Z) := by
  unfold Split
  constructor
  · rintro ⟨W,c,d⟩
    rw [spectrum_map e h k Z,spectrum_map e h k W] at d
    exact ⟨_,e.isCompl_iff.mp c,d⟩
  rintro ⟨W,c,d⟩
  obtain ⟨B,rfl⟩ := e.surjective W
  rw [← spectrum_map e h k Z,← spectrum_map e h k B] at d
  exact ⟨_,e.isCompl_iff.mpr c,d⟩

theorem observable_map (Z : L) : Observable p q Z ↔ Observable r s (e Z) := by
  constructor
  · rintro ⟨f,t,rfl⟩
    exact ⟨e ∘ f,fun i => (split_map e h k _).mp (t i),(e.map_iSup _).symm⟩
  rintro ⟨f,t,eq⟩
  refine ⟨e.symm ∘ f,fun i => (split_map e h k _).mpr ?_,?_⟩
  · simpa using t i
  exact (e.symm.map_iSup _).symm.trans
    ((congrArg _ eq).trans (e.symm_apply_apply _))

end Order.Likelihood
