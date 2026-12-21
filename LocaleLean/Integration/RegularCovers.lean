/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RegularSurvivor
import LocaleLean.Integration.NoExactJoins

/-! # A covering theorem for countable meets of regular regions

A countable cover by zero regions must contain a nonempty relative
cut if the meet is nonempty. This is stronger than absence of a
cover by regions containing no nonempty meet of the same kind.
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


include f g b

theorem meet_demands (R : ℕ → L) (k : ∀ i, ￢￢(R i) = R i)
    (P : ℕ → X → Prop)
    (dense : ∀ i v, D v ≤ (⨅ i, R i) → ∀ r : ℝ, (μ v).toReal < r →
      ∃ w, v ≤ w ∧ D w ≤ (⨅ i, R i) ∧ (μ w).toReal < r ∧ P i w)
    (up : ∀ i, IsUpperSet {v | P i v})
    (u : X) (n : u ≠ ⊤) (d : D u ≤ ⨅ i, R i) :
    ∃ v, v ≠ ⊤ ∧ (∀ i, P i v) ∧ D v ≤ ⨅ i, R i := by
  let H (v : X) := D v ≤ ⨅ i, R i
  obtain ⟨B,base⟩ := b
  obtain ⟨v,m,p,s⟩ := build f g H P dense up (fun i => R i.unpair.1) (fun _ => k _)
    (fun i => B i.unpair.2) u n d
  refine ⟨v,m,p,_root_.le_iInf fun i => (clear_iff _ _).mpr ?_⟩
  intro x e
  apply base
  intro j z
  have q := s (Nat.pair i j)
  simp only [Nat.unpair_pair] at q
  obtain ⟨w,l,r,o⟩ := q ((inf_le_inf_left _ (openSub_mono z)).trans e)
  exact ((clear_iff _ _).mp (le_trans l (_root_.iInf_le R i)) _ r).trans o

theorem avoid_cuts (R : ℕ → L) (k : ∀ i, ￢￢(R i) = R i)
    (T : ℕ → L) (t : ∀ i, μ.outerSub (T i) = 0)
    (h : ∀ i, ¬ ContainsCut (T i) (⨅ i, R i)) (u : X) (n : u ≠ ⊤) (d : D u ≤ ⨅ i, R i) :
    ∃ v, v ≠ ⊤ ∧ (∀ i, T i ≤ openSub v) ∧ D v ≤ ⨅ i, R i := by
  let H (v : X) := D v ≤ ⨅ i, R i
  let P (i : ℕ) (v : X) := T i ≤ openSub v
  have dense (i v) (q : H v) (r : ℝ) (p : (μ v).toReal < r) :
      ∃ w, v ≤ w ∧ H w ∧ (μ w).toReal < r ∧ P i w := by
    have l : μ.outerSub (T i) < ENNReal.ofReal (r - (μ v).toReal) := by
      rw [t i]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr p)
    obtain ⟨z,y⟩ := iInf_lt_iff.mp l
    obtain ⟨a,j⟩ := iInf_lt_iff.mp y
    obtain ⟨w,m,c,o,e⟩ := shrink_preserving (h i) g b q (show v ≤ v ⊔ z from le_sup_left)
      (a.trans (openSub_mono le_sup_right))
    refine ⟨w,m,o,?_,e⟩
    have s := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨μ.measure_ne_top _,μ.measure_ne_top _⟩) ((μ.mono c).trans (μ.map_sup v z))
    rw [ENNReal.toReal_add (μ.measure_ne_top _) (μ.measure_ne_top _)] at s
    exact s.trans_lt (lt_sub_iff_add_lt'.mp (ENNReal.toReal_lt_of_lt_ofReal j))
  have up (i) : IsUpperSet {v | P i v} := fun _ _ l a => le_trans a (openSub_mono l)
  exact meet_demands f g b R k P dense up u n d

/-- A nonempty meet covered by countably many null regions has a
nonempty cut inside one member of the cover. No atomlessness needed. -/
theorem cut_of_cover (R : ℕ → L) (k : ∀ i, ￢￢(R i) = R i)
    (T : ℕ → L) (t : ∀ i, μ.outerSub (T i) = 0)
    (n : (⨅ i, R i) ≠ ⊥) (l : (⨅ i, R i) ≤ ⨆ i, T i) :
    ∃ i, ContainsCut (T i) (⨅ i, R i) := by
  by_contra! h
  apply n
  apply bot_unique
  apply le_of_clear_principal_le b
  intro u d
  rw [clear_bot_iff]
  by_contra p
  obtain ⟨v,w,c,m⟩ := avoid_cuts f g b R k T t h u p d
  have z := (clear_open_iff _ _).mp (m.trans (l.trans (_root_.iSup_le c)))
  exact w (top_unique (z ⊤ inf_le_right))

end SigmaValuation.RegularAvoidance
end
