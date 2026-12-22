/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.WalkAlong
import LocaleLean.Measure.QuadraticGrowth

/-! # Random walks on spaces of at most quadratic growth

Let `d` invertible maps preserve a measure. At each step choose one of the maps at random and
apply it or its inverse, all `2 d` moves equally likely. Suppose that the maps move points by
a bounded distance, and that balls of radius `r` have measure at most `C * r ^ 2`. Then the
walk satisfies the zero-one law exactly when the maps are jointly ergodic
(`growth_iff_ergodic`).

The walk that the maps make on a single orbit need not be recurrent. The proof works with the
whole space instead: bounded subharmonic functions are invariant because there are cutoffs of
small energy.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

namespace MarkovChain
noncomputable section
open Polya

variable {X : Type*} [MeasurableSpace X] {π : Measure X} {d : ℕ} (T : Fin d → X ≃ᵐ X)

/-- Apply one of the maps or its inverse. -/
def move (c : Fin d × Bool) (x : X) : X := if c.2 then T c.1 x else (T c.1).symm x

/-- Several moves, the last one in the list first. -/
def moves (w : List (Fin d × Bool)) (x : X) : X := w.foldr (move T) x

theorem moves_append (w u : List (Fin d × Bool)) (x : X) :
    moves T (w ++ u) x = moves T w (moves T u x) := List.foldr_append

variable {T} (hT : ∀ i, MeasurePreserving (T i) π π)

include hT in
theorem move_preserving (c : Fin d × Bool) : MeasurePreserving (move T c) π π := by
  obtain ⟨i, b⟩ := c
  cases b
  · exact (hT i).symm (T i)
  · exact hT i

include hT in
theorem moves_preserving (w : List (Fin d × Bool)) : MeasurePreserving (moves T w) π π := by
  induction w with
  | nil => exact .id π
  | cons c w ih => exact (move_preserving hT c).comp ih

theorem measurable_move : Measurable fun p : (Fin d × Bool) × X => move T p.1 p.2 :=
  measurable_from_prod_countable_right fun c => by
    obtain ⟨i, b⟩ := c
    cases b
    · exact (T i).symm.measurable
    · exact (T i).measurable

include hT in
theorem move_nonsingular : Nonsingular (neighbours d) π (move T) :=
  nonsingular_along (T := move T) (ξ := id) fun c => (move_preserving hT c).quasiMeasurePreserving

/-- The maps are jointly ergodic. -/
def JointlyErgodic (T : Fin d → X ≃ᵐ X) (π : Measure X) : Prop :=
  ∀ B, MeasurableSet B → (∀ i, T i ⁻¹' B = B) → π B = 0 ∨ π Bᶜ = 0

theorem ergodic_of_trivialAE [NeZero d] [SFinite π]
    (tr : TrivialAE (neighbours d) π (move T)) : JointlyErgodic T π := by
  intro B mB inv
  have back (i x) : (T i).symm x ∈ B ↔ x ∈ B := by
    have := Set.ext_iff.mp (inv i) ((T i).symm x)
    rwa [Set.mem_preimage, MeasurableEquiv.apply_symm_apply, Iff.comm] at this
  have k := tr (Set.univ ×ˢ B) (.prod .univ mB) fun z hz => by
    refine ⟨trivial, ?_⟩
    change move T (z.1 0) z.2 ∈ B
    unfold move
    split
    · exact (inv _).ge hz.2
    · exact (back _ _).mpr hz.2
  have c : ((Set.univ : Set (ℕ → Fin d × Bool)) ×ˢ B)ᶜ = Set.univ ×ˢ Bᶜ := by
    ext z; simp
  rwa [c, Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul, one_mul] at k

include hT in
/-- A function that does not change along jointly ergodic maps is constant. -/
theorem const_of_invariant (erg : JointlyErgodic T π) {h : X → ℝ≥0∞} (mh : Measurable h)
    (inv : ∀ i, ∀ᵐ x ∂π, h (T i x) = h x) : ∃ c, ∀ᵐ x ∂π, h x = c := by
  have one (c : Fin d × Bool) : ∀ᵐ x ∂π, h (move T c x) = h x := by
    obtain ⟨i, b⟩ := c
    cases b
    · refine (((hT i).symm (T i)).quasiMeasurePreserving.ae (inv i)).mono fun x hx => ?_
      rw [MeasurableEquiv.apply_symm_apply] at hx
      exact hx.symm
    · exact inv i
  have all : ∀ᵐ x ∂π, ∀ w, h (moves T w x) = h x := by
    refine ae_all_iff.mpr fun w => ?_
    induction w with
    | nil => exact .of_forall fun _ => rfl
    | cons c w ih =>
      filter_upwards [ih, (moves_preserving hT w).quasiMeasurePreserving.ae (one c)] with x a b
      exact b.trans a
  refine ae_const_of_levels fun θ => ?_
  let B : Set X := ⋂ w, moves T w ⁻¹' {x | h x ≤ θ}
  have mB : MeasurableSet B := .iInter fun w =>
    (moves_preserving hT w).measurable (measurableSet_le mh measurable_const)
  have stay (c x) (hx : x ∈ B) : move T c x ∈ B := Set.mem_iInter.mpr fun w => by
    have := Set.mem_iInter.mp hx (w ++ [c])
    rwa [Set.mem_preimage, moves_append] at this
  have invB (i) : T i ⁻¹' B = B := by
    ext x
    refine ⟨fun hx => ?_, stay (i, true) x⟩
    have := stay (i, false) _ hx
    change (T i).symm (T i x) ∈ B at this
    rwa [MeasurableEquiv.symm_apply_apply] at this
  rcases erg B mB invB with z | z
  · refine .inr ?_
    filter_upwards [all, measure_eq_zero_iff_ae_notMem.mp z] with x c nx
    exact not_le.mp fun le => nx (Set.mem_iInter.mpr fun w => (c w).trans_le le)
  · exact .inl ((measure_eq_zero_iff_ae_notMem.mp z).mono fun x nx =>
      Set.mem_iInter.mp (not_not.mp nx) [])

omit [MeasurableSpace X] in
/-- The averaging inequality in real numbers. -/
theorem average_real [NeZero d] {φ : Fin d × Bool → X → X} {h : X → ℝ≥0∞} (h1 : ∀ x, h x ≤ 1)
    {x : X} (sub : h x ≤ ∫⁻ a, h (φ a x) ∂neighbours d) :
    2 * d * (h x).toReal ≤ ∑ i, ((h (φ (i, true) x)).toReal + (h (φ (i, false) x)).toReal) := by
  have fin (x) : h x ≠ ⊤ := ((h1 x).trans_lt ENNReal.one_lt_top).ne
  have d0 : (2 * d : ℝ≥0∞) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne d))
  rw [lintegral_neighbours, ← ENNReal.mul_le_iff_le_inv d0 (by finiteness)] at sub
  have k := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ =>
    ENNReal.add_ne_top.mpr ⟨fin _, fin _⟩) sub
  rw [ENNReal.toReal_sum fun i _ => ENNReal.add_ne_top.mpr ⟨fin _, fin _⟩] at k
  simpa [ENNReal.toReal_add, fin] using k

section Growth
variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {ν : Measure Y}
  {S : Fin d → Y ≃ᵐ Y} (hS : ∀ i, MeasurePreserving (S i) ν ν) (o : Y) {C R : ℝ} (C0 : 0 ≤ C)
  (vol : ∀ r, 1 ≤ r → ν (closedBall o r) ≤ ENNReal.ofReal (C * r ^ 2))
  (near : ∀ i y, dist (S i y) y ≤ R)

include hS C0 vol near in
theorem liouville_growth [NeZero d] (erg : JointlyErgodic S ν) :
    LiouvilleAE (neighbours d) ν (move S) := by
  intro h mh h1 sub
  have fin (x) : h x ≠ ⊤ := ((h1 x).trans_lt ENNReal.one_lt_top).ne
  refine const_of_invariant hS erg mh fun i => ?_
  refine (Energy.invariant_of_cutoffs hS mh.ennreal_toReal (fun x => ENNReal.toReal_nonneg)
    (fun x => ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1 x)) ?_
    (Energy.cutoff_measurable o) (Energy.cutoff_integrable o C0 vol) (Energy.cutoff_tendsto o)
    (fun i => Energy.cutoff_energy o C0 vol (S i).measurable (near i)) i).mono fun x hx =>
      (ENNReal.toReal_eq_toReal_iff' (fin _) (fin _)).mp hx
  refine sub.mono fun x hx => ?_
  rw [Fintype.card_fin]
  exact average_real h1 hx

include hS C0 vol near in
/-- **At most quadratic growth.** The walk satisfies the zero-one law exactly when the maps
are jointly ergodic. -/
theorem growth_iff_ergodic [NeZero d] [SFinite ν] :
    TrivialAE (neighbours d) ν (move S) ↔ JointlyErgodic S ν :=
  ⟨ergodic_of_trivialAE, fun erg => trivialAE_of_liouvilleAE measurable_move
    (move_nonsingular hS) (liouville_growth hS o C0 vol near erg)⟩

end Growth
end
end MarkovChain
