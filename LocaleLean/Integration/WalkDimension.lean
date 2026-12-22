/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.WalkGrowth
import LocaleLean.Measure.TightFrame

/-! # Random walks on Euclidean space

Let `v i` be finitely many vectors in a Euclidean space. Move a point by one of the vectors
`v i` or `- v i`, all equally likely. For this walk and Lebesgue measure the zero-one law and
minimality are equivalent, and both hold exactly when

* the sums of the vectors are dense, and
* the dimension of the space is at most two

(`walk_zero_one_iff`, `walk_minimal_iff`). The number of vectors does not matter.

On the line take three numbers without rational relations. On each orbit the walk is
the simple walk on `ℤ ^ 3`, which is not recurrent. Still the zero-one law holds. From every
real number, every nonempty open set is visited almost surely, but some point of the orbit
is missed with positive probability (`independent_steps`).
-/

open TopologicalSpace MeasureTheory SigmaValuation SigmaSublocale Module Metric
open scoped ENNReal RealInnerProductSpace

namespace MarkovChain
noncomputable section
open Polya

section Steps
variable {E : Type*} [NormedAddCommGroup E] {d : ℕ} (v : Fin d → E)

/-- Add one of the vectors or its negative. -/
def stepBy (c : Fin d × Bool) (x : E) : E := if c.2 then v c.1 + x else -v c.1 + x

/-- All sums of the vectors and their negatives. -/
def sums : AddSubgroup E := AddSubgroup.closure (Set.range v)

theorem mem_sums (i : Fin d) : v i ∈ sums v := AddSubgroup.subset_closure ⟨i, rfl⟩

theorem stepBy_continuous : Continuous fun p : (Fin d × Bool) × E => stepBy v p.1 p.2 := by
  refine continuous_prod_of_discrete_left.mpr fun c => ?_
  obtain ⟨i, b⟩ := c
  cases b
  · exact continuous_const_add (-v i)
  · exact continuous_const_add (v i)

/-- Two walks with the same samples keep their difference. -/
theorem stepBy_translate (n : ℕ) (ω : ℕ → Fin d × Bool) (y z : E) :
    ((chain (stepBy v))^[n] (ω, y + z)).2 = ((chain (stepBy v))^[n] (ω, y)).2 + z := by
  induction n generalizing ω y with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    change ((chain (stepBy v))^[n] (tail ω, stepBy v (ω 0) (y + z))).2 =
      ((chain (stepBy v))^[n] (tail ω, stepBy v (ω 0) y)).2 + z
    rw [← ih]
    congr 3
    unfold stepBy
    split <;> rw [add_assoc]

variable [NeZero d]

/-- **Without dense sums** some open set is not visited from an open set of points. -/
theorem dense_of_visits [MeasurableSpace E] [BorelSpace E] {π : Measure E} [π.IsOpenPosMeasure]
    (vis : ∀ U : Opens E, π U ≠ 0 → VisitsSet (neighbours d) π (stepBy v) U) :
    Dense (sums v : Set E) := by
  by_contra nd
  obtain ⟨x, hx⟩ := not_forall.mp nd
  have ne : (sums v : Set E).Nonempty := ⟨0, (sums v).zero_mem⟩
  have pos := (infDist_pos_iff_notMem_closure ne).mp hx
  let δ := infDist x (sums v : Set E)
  let N : Set E := {s | infDist s (sums v : Set E) < δ / 2}
  have oN : IsOpen N := isOpen_lt (continuous_infDist_pt _) continuous_const
  have zN : (0 : E) ∈ N := by
    change infDist 0 (sums v : Set E) < δ / 2
    rw [infDist_zero_of_mem (sums v).zero_mem]
    exact half_pos pos
  have stay (c s) (hs : s ∈ N) : stepBy v c s ∈ N := by
    obtain ⟨q, hq, l⟩ := (infDist_lt_iff ne).mp hs
    refine (infDist_lt_iff ne).mpr ?_
    unfold stepBy
    split
    · exact ⟨v c.1 + q, (sums v).add_mem (mem_sums v _) hq, by rwa [dist_add_left]⟩
    · exact ⟨-v c.1 + q, (sums v).add_mem ((sums v).neg_mem (mem_sums v _)) hq, by
        rwa [dist_add_left]⟩
  have stays (n : ℕ) : ∀ (ω : ℕ → Fin d × Bool) (s), s ∈ N →
      ((chain (stepBy v))^[n] (ω, s)).2 ∈ N := by
    induction n with
    | zero => exact fun _ _ h => h
    | succ n ih =>
      intro ω s hs
      rw [Function.iterate_succ_apply]
      exact ih _ _ (stay _ _ hs)
  let U : Opens E := ⟨ball x (δ / 2), isOpen_ball⟩
  have v1 := vis U (isOpen_ball.measure_ne_zero π ⟨x, mem_ball_self (half_pos pos)⟩)
  obtain ⟨s, hs, k⟩ := (Measure.dense_of_ae v1).inter_open_nonempty N oN ⟨0, zN⟩
  have k' : ∀ᵐ ω ∂samples (neighbours d), ∃ n, ((chain (stepBy v))^[n] (ω, s)).2 ∈ (U : Set E) := k
  obtain ⟨ω, n, hn⟩ := k'.exists
  obtain ⟨q, hq, l⟩ := (infDist_lt_iff ne).mp (stays n ω s hs)
  have near : dist _ x < δ / 2 := hn
  replace l : dist _ q < δ / 2 := l
  have := dist_triangle_left x q ((chain (stepBy v))^[n] (ω, s)).2
  have := infDist_le_dist_of_mem (x := x) hq
  change δ ≤ _ at this
  linarith

omit [NeZero d] in
/-- If open sets of positive measure are visited from almost every point, then nonempty
open sets are visited from every point. -/
theorem visits_everywhere [MeasurableSpace E] [BorelSpace E] {π : Measure E} [π.IsOpenPosMeasure]
    (vis : ∀ U : Opens E, π U ≠ 0 → VisitsSet (neighbours d) π (stepBy v) U)
    (x : E) {U : Set E} (oU : IsOpen U) (ne : U.Nonempty) :
    ∀ᵐ ω ∂samples (neighbours d), ∃ n, ((chain (stepBy v))^[n] (ω, x)).2 ∈ U := by
  obtain ⟨u, hu⟩ := ne
  obtain ⟨r, r0, sub⟩ := Metric.isOpen_iff.mp oU u hu
  have v1 := vis ⟨ball u (r / 2), isOpen_ball⟩
    (isOpen_ball.measure_ne_zero π ⟨u, mem_ball_self (half_pos r0)⟩)
  obtain ⟨s, hs, k⟩ := (Measure.dense_of_ae v1).inter_open_nonempty (ball x (r / 2)) isOpen_ball
    ⟨x, mem_ball_self (half_pos r0)⟩
  refine Filter.Eventually.mono k fun ω ⟨n, hn⟩ => ⟨n, sub ?_⟩
  have e := stepBy_translate v n ω s (x - s)
  rw [add_sub_cancel] at e
  rw [e, mem_ball, dist_eq_norm]
  have a : ‖((chain (stepBy v))^[n] (ω, s)).2 - u‖ < r / 2 := by
    rw [← dist_eq_norm]; exact hn
  have b : ‖x - s‖ < r / 2 := by rw [← dist_eq_norm, dist_comm]; exact hs
  calc _ = ‖(((chain (stepBy v))^[n] (ω, s)).2 - u) + (x - s)‖ := by congr 1; abel
    _ ≤ _ := norm_add_le _ _
    _ < r := by linarith

end Steps

section Euclid
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {d : ℕ} (v : Fin d → E)

/-! ### Dimension at most two -/

/-- The translations by the vectors. -/
def shifts (i : Fin d) : E ≃ᵐ E := MeasurableEquiv.addLeft (v i)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem stepBy_eq [SecondCountableTopology E] : stepBy v = move (shifts v) := by
  funext c x
  obtain ⟨i, b⟩ := c
  cases b
  · change -v i + x = (MeasurableEquiv.addLeft (v i)).symm x
    rw [MeasurableEquiv.symm_addLeft]
    rfl
  · rfl

theorem shifts_preserving (i : Fin d) : MeasurePreserving (shifts v i) (volume : Measure E) :=
  measurePreserving_add_left volume (v i)

theorem stepBy_nonsingular : Nonsingular (neighbours d) (volume : Measure E) (stepBy v) := by
  rw [stepBy_eq]
  exact move_nonsingular (shifts_preserving v)

variable {v} in
theorem ergodic_of_sums (dense : Dense (sums v : Set E)) :
    JointlyErgodic (shifts v) (volume : Measure E) := by
  intro B mB inv
  by_contra! pos
  have all : ∀ q ∈ sums v, ∀ x, q + x ∈ B ↔ x ∈ B := by
    intro q hq
    induction hq using AddSubgroup.closure_induction with
    | mem q h => obtain ⟨i, rfl⟩ := h; exact Set.ext_iff.mp (inv i)
    | zero => intro x; rw [zero_add]
    | add a b _ _ ha hb => intro x; rw [add_assoc, ha, hb]
    | neg a _ ha => intro x; rw [← ha, add_neg_cancel_left]
  obtain ⟨q, hq, x, hx, out⟩ := Euclidean.exists_dense_translate dense mB mB.compl pos.1 pos.2
  exact out ((all q hq x).mpr hx)

/-- In dimension at most two, balls grow at most quadratically. -/
theorem ball_growth (dim : finrank ℝ E ≤ 2) (r : ℝ) (hr : 1 ≤ r) :
    (volume : Measure E) (closedBall 0 r) ≤
      ENNReal.ofReal ((volume (ball (0 : E) 1)).toReal * r ^ 2) := by
  rw [Measure.addHaar_closedBall volume (0 : E) (zero_le_one.trans hr), mul_comm (ENNReal.toReal _),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hr dim)) _

variable {v} in
theorem trivial_of_dense [NeZero d] (dense : Dense (sums v : Set E)) (dim : finrank ℝ E ≤ 2) :
    TrivialAE (neighbours d) (volume : Measure E) (stepBy v) := by
  rw [stepBy_eq]
  refine (growth_iff_ergodic (shifts_preserving v) (0 : E) ENNReal.toReal_nonneg (ball_growth dim)
    (R := ∑ i, ‖v i‖) fun i y => ?_).mpr (ergodic_of_sums dense)
  change dist (v i + y) y ≤ _
  rw [dist_eq_norm, add_sub_cancel_right]
  exact Finset.single_le_sum (f := fun i => ‖v i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

/-! ### Dimension three and above -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- In tight coordinates `(|x| ^ 2 + 40) ^ (-1 / 4)` shrinks on average. -/
theorem tight_shrinks {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (L : E →ₗ[ℝ] F)
    {D : ℕ} (hD : 3 ≤ D) (one : ∀ i, ‖L (v i)‖ ≤ 1) (sum : ∑ i, ‖L (v i)‖ ^ 2 = D)
    (tight : ∀ x, ∑ i, ⟪L x, L (v i)⟫ ^ 2 = ‖L x‖ ^ 2) (x : E) :
    ∑ i, (root (‖L (stepBy v (i, true) x)‖ ^ 2 + 40) +
      root (‖L (stepBy v (i, false) x)‖ ^ 2 + 40)) ≤ 2 * d * root (‖L x‖ ^ 2 + 40) := by
  let s := ‖L x‖ ^ 2 + 40
  have hs : 0 < s := by positivity
  have hD' : (3 : ℝ) ≤ D := by exact_mod_cast hD
  have pair (i) : root (‖L (stepBy v (i, true) x)‖ ^ 2 + 40) +
      root (‖L (stepBy v (i, false) x)‖ ^ 2 + 40) ≤
      root s * (2 - ‖L (v i)‖ ^ 2 / (2 * s) +
        3 / 8 * (‖L (v i)‖ ^ 2 + 4 * ⟪L x, L (v i)⟫ ^ 2) / s ^ 2) := by
    set e := ‖L (v i)‖ ^ 2 with he
    set c := ⟪L x, L (v i)⟫ with hc
    have e0 : 0 ≤ e := sq_nonneg _
    have e1 : e ≤ 1 := pow_le_one₀ (norm_nonneg _) (one i)
    have cb : |c| ≤ ‖L x‖ := (abs_real_inner_le_norm _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (one i))
    obtain ⟨c1, c2⟩ := abs_le.mp cb
    have f1 : ‖L (stepBy v (i, true) x)‖ ^ 2 + 40 = s * (1 + (e + 2 * c) / s) := by
      change ‖L (v i + x)‖ ^ 2 + 40 = _
      rw [map_add, norm_add_sq_real, real_inner_comm, mul_add, mul_one, mul_div_cancel₀ _ hs.ne']
      simp only [s, he, hc]; ring
    have f2 : ‖L (stepBy v (i, false) x)‖ ^ 2 + 40 = s * (1 + (e - 2 * c) / s) := by
      change ‖L (-v i + x)‖ ^ 2 + 40 = _
      rw [map_add, map_neg, norm_add_sq_real, norm_neg, inner_neg_left, real_inner_comm, mul_add,
        mul_one, mul_div_cancel₀ _ hs.ne']
      simp only [s, he, hc]; ring
    have big : 5 * (1 + 2 * ‖L x‖) ≤ s := by
      simp only [s]; nlinarith [sq_nonneg (‖L x‖ - 5)]
    have a1 : |(e + 2 * c) / s| ≤ 1 / 5 := by
      rw [abs_div, abs_of_pos hs, div_le_iff₀ hs, abs_le]
      constructor <;> linarith
    have a2 : |(e - 2 * c) / s| ≤ 1 / 5 := by
      rw [abs_div, abs_of_pos hs, div_le_iff₀ hs, abs_le]
      constructor <;> linarith
    rw [f1, f2, root_mul hs.le (by linarith [(abs_le.mp a1).1]),
      root_mul hs.le (by linarith [(abs_le.mp a2).1]), ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (root_nonneg hs.le)
    refine (add_le_add (root_near a1) (root_near a2)).trans ?_
    have form : 1 - (e + 2 * c) / s / 4 + 3 / 16 * ((e + 2 * c) / s) ^ 2 +
        (1 - (e - 2 * c) / s / 4 + 3 / 16 * ((e - 2 * c) / s) ^ 2) =
        2 - e / (2 * s) + 3 / 8 * (e ^ 2 + 4 * c ^ 2) / s ^ 2 := by field_simp; ring
    rw [form]
    have : e ^ 2 ≤ e := by nlinarith
    gcongr
  refine (Finset.sum_le_sum fun i _ => pair i).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, sum, tight,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (root_nonneg hs.le)
  have : 3 / 8 * ((D : ℝ) + 4 * ‖L x‖ ^ 2) / s ^ 2 ≤ D / (2 * s) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have k : 3 / 4 * ((D : ℝ) + 4 * ‖L x‖ ^ 2) ≤ D * s := by
      simp only [s]; nlinarith [sq_nonneg ‖L x‖]
    nlinarith [mul_le_mul_of_nonneg_right k hs.le]
  linarith

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
/-- If `f ≤ 1` shrinks on average, then `1 - f` grows on average. -/
theorem grows_of_shrinks [NeZero d] {φ : Fin d × Bool → E → E} {f : E → ℝ} (f1 : ∀ x, f x ≤ 1)
    {x : E} (h : ∑ i, (f (φ (i, true) x) + f (φ (i, false) x)) ≤ 2 * d * f x) :
    ENNReal.ofReal (1 - f x) ≤ ∫⁻ a, ENNReal.ofReal (1 - f (φ a x)) ∂neighbours d := by
  have hd : (0 : ℝ) < 2 * d := by have := NeZero.pos d; positivity
  have c : (2 * d : ℝ≥0∞) = ENNReal.ofReal (2 * d) := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  have p (y) : 0 ≤ 1 - f y := sub_nonneg.mpr (f1 y)
  rw [lintegral_neighbours]
  simp only [← ENNReal.ofReal_add (p _) (p _)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => add_nonneg (p _) (p _), c,
    ← ENNReal.ofReal_inv_of_pos hd, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((le_inv_mul_iff₀ hd).mpr ?_)
  have : ∑ i, ((1 - f (φ (i, true) x)) + (1 - f (φ (i, false) x))) =
      2 * d - ∑ i, (f (φ (i, true) x) + f (φ (i, false) x)) := by
    rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    calc _ = ∑ _i : Fin d, (2 : ℝ) := Finset.sum_congr rfl fun i _ => by ring
      _ = 2 * d := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                        mul_comm]
  rw [this]
  linarith

variable {v} in
/-- **In dimension three and above** some open set is not visited. -/
theorem dim_of_visits [NeZero d] (dense : Dense (sums v : Set E))
    (vis : ∀ U : Opens E, volume (U : Set E) ≠ 0 → VisitsSet (neighbours d) volume (stepBy v) U) :
    finrank ℝ E ≤ 2 := by
  by_contra! dim
  have span : Submodule.span ℝ (Set.range v) = ⊤ := by
    have cl : IsClosed (Submodule.span ℝ (Set.range v) : Set E) :=
      Submodule.isClosed_of_finiteDimensional _
    have sub : (sums v : Set E) ⊆ Submodule.span ℝ (Set.range v) :=
      (AddSubgroup.closure_le (K := (Submodule.span ℝ (Set.range v)).toAddSubgroup)).mpr
        Submodule.subset_span
    refine Submodule.eq_top_iff'.mpr fun x => ?_
    exact cl.closure_subset_iff.mpr sub (dense x)
  obtain ⟨L, inj, one, sum, tight⟩ := exists_tight span
  let f (x : E) : ℝ := root (‖L x‖ ^ 2 + 40)
  have base (x : E) : (0 : ℝ) < ‖L x‖ ^ 2 + 40 := by positivity
  have f1 (x) : f x ≤ 1 := root_le (base x) zero_le_one (by linarith [sq_nonneg ‖L x‖])
  have cf : Continuous f := by
    have cL : Continuous L := L.continuous_of_finiteDimensional
    have c2 : Continuous fun x => ‖L x‖ ^ 2 + 40 := (cL.norm.pow 2).add continuous_const
    exact (c2.inv₀ fun x => (base x).ne').rpow_const fun x => .inr (by norm_num)
  let h (x : E) : ℝ≥0∞ := ENNReal.ofReal (1 - f x)
  have ch : Continuous h := ENNReal.continuous_ofReal.comp (continuous_const.sub cf)
  have sub (x) : h x ≤ ∫⁻ a, h (stepBy v a x) ∂neighbours d :=
    grows_of_shrinks f1 (tight_shrinks v L dim one sum tight x)
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨y, hy⟩ := exists_ne (0 : E)
  have lt : h 0 < h y := by
    have pos : 0 < ‖L y‖ := norm_pos_iff.mpr fun z => hy (inj (z.trans (map_zero L).symm))
    have l : f y < f 0 := by
      refine Real.rpow_lt_rpow (inv_nonneg.mpr (base y).le) ?_ (by norm_num)
      rw [map_zero, norm_zero]
      exact inv_strictAnti₀ (by norm_num) (by nlinarith)
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [f1 0])).mpr (by linarith)
  obtain ⟨θ, l, u⟩ := exists_between lt
  have o1 : IsOpen {x | h x < θ} := isOpen_lt ch continuous_const
  have o2 : IsOpen {x | θ < h x} := isOpen_lt continuous_const ch
  have v1 := vis ⟨_, o1⟩ (o1.measure_ne_zero volume ⟨0, l⟩)
  have k := le_of_visits (θ := θ) (stepBy_continuous v).measurable (stepBy_nonsingular v)
    ch.measurable (fun x => ENNReal.ofReal_le_one.mpr
      (sub_le_self _ (root_nonneg (base x).le))) (.of_forall sub)
    (v1.mono fun s hs => hs.mono fun ω ⟨n, hn⟩ => ⟨n, le_of_lt (show h _ < θ from hn)⟩)
  refine o2.measure_ne_zero volume ⟨y, u⟩ (measure_mono_null (fun x hx => ?_) k)
  exact not_le.mpr (show θ < h x from hx)

/-! ### The criterion -/

variable [NeZero d]

theorem open_visits_iff :
    (∀ U : Opens E, volume (U : Set E) ≠ 0 → VisitsSet (neighbours d) volume (stepBy v) U) ↔
      Dense (sums v : Set E) ∧ finrank ℝ E ≤ 2 := by
  refine ⟨fun vis => ?_, fun ⟨dense, dim⟩ U pos => ?_⟩
  · have dense := dense_of_visits v vis
    exact ⟨dense, dim_of_visits dense vis⟩
  · exact visitsAE_of_trivialAE (stepBy_continuous v).measurable (trivial_of_dense dense dim) _
      U.isOpen.measurableSet pos

theorem visitsAE_iff : VisitsAE (neighbours d) (volume : Measure E) (stepBy v) ↔
    Dense (sums v : Set E) ∧ finrank ℝ E ≤ 2 :=
  ⟨fun vis => (open_visits_iff v).mp fun U => vis U U.isOpen.measurableSet, fun ⟨dense, dim⟩ =>
    visitsAE_of_trivialAE (stepBy_continuous v).measurable (trivial_of_dense dense dim)⟩

/-- **The zero-one law on Euclidean space** holds exactly when the sums of the steps are
dense and the dimension is at most two. -/
theorem walk_zero_one_iff :
    (∀ Z : SigmaSublocale (RandomStates (neighbours d) (volume : Measure E)),
      Stable (randomStates (neighbours d) volume (stepBy_continuous v) (stepBy_nonsingular v)) Z →
        (statesLaw (neighbours d) volume).outerSub Z = 0 ∨ Z = ⊤) ↔
      Dense (sums v : Set E) ∧ finrank ℝ E ≤ 2 :=
  (zero_one_iff_visitsAE _ _ _ _).trans (visitsAE_iff v)

/-- **Minimality** holds in the same cases. -/
theorem walk_minimal_iff :
    (∀ Z : SigmaSublocale (RandomStates (neighbours d) (volume : Measure E)),
      Stable (randomStates (neighbours d) volume (stepBy_continuous v) (stepBy_nonsingular v)) Z →
        Z ≠ ⊥ → IsDense Z) ↔ Dense (sums v : Set E) ∧ finrank ℝ E ≤ 2 :=
  (minimal_iff_visits_open _ _ _ _).trans (open_visits_iff v)

end Euclid

/-! ### Independent steps -/

section Independent
variable {E : Type*} [NormedAddCommGroup E] {d : ℕ} (v : Fin d → E)

/-- Translation by a sum of the vectors. -/
def slides (g : Fin d → ℤ) (x : E) : E := ∑ i, g i • v i + x

theorem slides_zero (x : E) : slides v 0 x = x := by simp [slides]

theorem slides_add (g h : Fin d → ℤ) (x : E) : slides v (g + h) x = slides v g (slides v h x) := by
  simp only [slides, Pi.add_apply, add_smul, Finset.sum_add_distrib, add_assoc]

/-- The step on `ℤ ^ d` that belongs to an outcome. -/
def units (c : Fin d × Bool) : Fin d → ℤ := Pi.single c.1 (if c.2 then 1 else -1)

theorem units_add : (fun c g => units c + g) = simple (d := d) := funext₂ fun _ _ => add_comm _ _

theorem stepBy_slides : stepBy v = fun c x => slides v (units c) x := by
  funext ⟨i, b⟩ x
  have e (z : ℤ) : ∑ j, (Pi.single i z : Fin d → ℤ) j • v j = z • v i := by
    rw [Finset.sum_eq_single i (fun j _ h => by rw [Pi.single_eq_of_ne h, zero_smul])
      (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]
  cases b <;> simp [stepBy, slides, units, e]

variable {v}

/-- **A point of the orbit is missed.** If at least three steps have no integer relations,
then from each point some point of the orbit is not almost surely visited. -/
theorem orbit_missed [NeZero d] (ind : LinearIndependent ℤ v) (hd : 3 ≤ d) (x : E) :
    ∃ g : Fin d → ℤ, ¬ ∀ᵐ ω ∂samples (neighbours d),
      ∃ n, ((chain (stepBy v))^[n] (ω, x)).2 = ∑ i, g i • v i + x := by
  have no : ¬ Visits (neighbours d) (simple (d := d)) := fun h => by
    have := (simple_polya d).mp h; omega
  obtain ⟨s, no⟩ := not_forall.mp no
  obtain ⟨t, hst⟩ := not_forall.mp no
  refine ⟨t - s, fun all => hst (all.mono fun ω ⟨n, hn⟩ => ⟨n, ?_⟩)⟩
  have a := orbit_state (T := slides v) (ξ := units) (slides_add v) n ω 0 x
  rw [slides_zero, ← stepBy_slides, hn, units_add] at a
  have b := orbit_state (T := fun g h : Fin d → ℤ => g + h) (ξ := units)
    (fun g h x => add_assoc g h x) n ω 0 s
  rw [zero_add, units_add] at b
  rw [b]
  have c := Fintype.linearIndependent_iff.mp ind (fun i => (t - s) i -
    ((chain (simple (d := d)))^[n] (ω, 0)).2 i) (by
      simp only [sub_smul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (add_right_cancel a))
  funext i
  have := c i
  simp only [Pi.sub_apply] at this
  simp only [Pi.add_apply]
  omega

theorem dense_of_irrational {v : Fin d → ℝ} {i j : Fin d} (irr : Irrational (v i / v j)) :
    Dense (sums v : Set ℝ) := by
  refine (dense_addSubgroupClosure_pair_iff.mpr irr).mono (AddSubgroup.closure_mono ?_)
  rintro _ (rfl | rfl)
  exacts [⟨i, rfl⟩, ⟨j, rfl⟩]

theorem irrational_of_independent {v : Fin d → ℝ} (ind : LinearIndependent ℤ v) {i j : Fin d}
    (ne : i ≠ j) : Irrational (v i / v j) := by
  rintro ⟨q, hq⟩
  have vj : v j ≠ 0 := ind.ne_zero j
  have den : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
  have rel : (q.den : ℤ) • v i + (-q.num) • v j = 0 := by
    rw [Rat.cast_def, div_eq_div_iff den vj] at hq
    simp only [zsmul_eq_mul, Int.cast_natCast, Int.cast_neg]
    linarith
  have two : LinearIndependent ℤ ![v i, v j] := by
    have inj : Function.Injective ![i, j] := by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [ne, ne.symm]
    convert ind.comp ![i, j] inj using 1
    funext a
    fin_cases a <;> rfl
  have := LinearIndependent.pair_iff.mp two _ _ rel
  exact q.den_ne_zero (by exact_mod_cast this.1)

/-- **Three or more independent steps on the line.** The zero-one law holds for Lebesgue
measure. From every real number every nonempty open set is visited almost surely, and some
point of the orbit is not. -/
theorem independent_steps [NeZero d] {v : Fin d → ℝ} (ind : LinearIndependent ℤ v) (hd : 3 ≤ d) :
    (∀ Z : SigmaSublocale (RandomStates (neighbours d) (volume : Measure ℝ)),
      Stable (randomStates (neighbours d) volume (stepBy_continuous v) (stepBy_nonsingular v)) Z →
        (statesLaw (neighbours d) volume).outerSub Z = 0 ∨ Z = ⊤) ∧
    (∀ (x : ℝ) (U : Set ℝ), IsOpen U → U.Nonempty →
      ∀ᵐ ω ∂samples (neighbours d), ∃ n, ((chain (stepBy v))^[n] (ω, x)).2 ∈ U) ∧
    ∀ x : ℝ, ∃ g : Fin d → ℤ, ¬ ∀ᵐ ω ∂samples (neighbours d),
      ∃ n, ((chain (stepBy v))^[n] (ω, x)).2 = ∑ i, g i • v i + x := by
  have dense := dense_of_irrational (irrational_of_independent ind
    (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (by simp))
  have cond : Dense (sums v : Set ℝ) ∧ finrank ℝ ℝ ≤ 2 := ⟨dense, by simp⟩
  exact ⟨(walk_zero_one_iff v).mpr cond, fun x U oU ne =>
    visits_everywhere v ((open_visits_iff v).mpr cond) x oU ne, orbit_missed ind hd⟩

end Independent
end
end MarkovChain
