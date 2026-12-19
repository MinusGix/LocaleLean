/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ClippingLimit

/-! # Almost sure convergence of L¹-bounded martingales

A large quote can carry substantial expected value on very little mass.
Discard the cells already large at the anchor time. The remaining
increments have small L¹ norm up to every finite horizon, so the weak
maximal inequality controls the entire tail there.
-/

open scoped LocaleIntegral ENNReal Topology
namespace LocaleLean.Integration
open SigmaValuation SignedLayer Filter SigmaCompleteLattice
noncomputable section
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]

namespace Observation
variable (P : Observation μ)

omit [IsFiniteValuation μ] in
theorem disjoint_large (x : L¹ₗ μ) (t : ℝ) (i : P.Index) (h : |P.quote x i| ≤ t) :
    Disjoint (P.cell i) (P.large x t) := by
  apply Finset.disjoint_sup_right.mpr
  intro j hj
  apply P.disjoint
  rintro rfl
  exact h.not_gt (Finset.mem_filter.mp hj).2

open Classical in
/-- Keep the quotes of the table on cells disjoint from U. -/
def off (U : X) (y : L¹ₗ μ) : L¹ₗ μ :=
  P.table fun i => if Disjoint (P.cell i) U then P.quote y i else 0

theorem off_split (U : X) {y : L¹ₗ μ} (hy : P.condExp y = y) :
    ‖y - P.off U y‖ + ‖P.off U y‖ = ‖y‖ := by
  have e : P.table (P.quote y) = y := hy
  unfold off
  conv_lhs => lhs; arg 1; lhs; rw [← e]
  conv_rhs => rw [← e]
  rw [← table_sub, norm_table, norm_table, norm_table, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp

theorem off_on {y : L¹ₗ μ} (hy : P.condExp y = y) {U V : X} (hu : P.Decides U) (hv : Disjoint V U) :
    (P.off U y).integralOn V = y.integralOn V := by
  rw [off, integralOn_table, ← P.sum_cells y V]
  apply Finset.sum_congr rfl
  intro i _
  split
  · have e := P.table_on (P.quote y) i (inf_le_left : P.cell i ⊓ V ≤ P.cell i)
    rw [← e, ← condExp_apply, hy]
  next h =>
    have d := hv.symm.mono_left ((hu i).resolve_right h)
    rw [d.eq_bot, zero_mul]
    induction y using Quotient.inductionOn with
    | _ p => change 0 = p.integralOn ⊥; simp [IntegrablePair.integralOn]

theorem off_zero (y : L¹ₗ μ) {U V : X} (hv : V ≤ U) :
    (P.off U y).integralOn V = 0 := by
  rw [off, integralOn_table]
  apply Finset.sum_eq_zero
  intro i _
  split
  next h => rw [(h.mono_right hv).eq_bot]; simp
  · rw [zero_mul]

variable {P} {Q : Observation μ}

theorem Refines.off_bound (h : P.Refines Q) (U : X) (hu : Q.Decides U)
    {y : L¹ₗ μ} (hy : P.condExp y = y)
    (hz : ∀ i, Disjoint (Q.cell i) U → y.integralOn (Q.cell i) = 0) :
    ‖P.off U y‖ + ‖Q.condExp y‖ ≤ ‖y‖ := by
  have z : Q.condExp (P.off U y) = 0 := by
    rw [Observation.condExp_apply]
    have eq : Q.quote (P.off U y) = Q.quote 0 := by
      funext i
      rw [quote, quote, integralOn_zero]
      rcases hu i with e | e
      · rw [P.off_zero y e]
      · rw [P.off_on hy (hu.mono h) e, hz i e]
    rw [eq, ← condExp_apply, map_zero]
  have b := Q.norm_condExp_le (y - P.off U y)
  rw [map_sub, z, sub_zero] at b
  exact (add_le_add_right b _).trans (by rw [add_comm, P.off_split U hy])

end Observation

namespace ObservationFiltration
variable {F : ObservationFiltration μ} {s : ℕ → L¹ₗ μ}

private theorem mass_join (U V : X) :
    (μ (U ⊔ V)).toReal ≤ (μ U).toReal + (μ V).toReal :=
  (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨μ.measure_ne_top _, μ.measure_ne_top _⟩)
    (μ.map_sup U V)).trans ENNReal.toReal_add_le

private theorem mass_mono {U V : X} (h : U ≤ V) :
    (μ U).toReal ≤ (μ V).toReal :=
  ENNReal.toReal_mono (μ.measure_ne_top _) (μ.mono h)

private theorem Martingale.horizon (hs : F.Martingale s) {N M : ℕ} (hm : N ≤ M)
    {K : ℝ} :
    let a := (F.atTime N).capped K (s N)
    let W := (F.atTime N).large (s N) K
    ∃ z : L¹ₗ μ, ‖z‖ + ‖s N - a‖ ≤ ‖s M - a‖ ∧
      ∀ n, N ≤ n → n ≤ M → ∀ i, ¬ (F.atTime n).cell i ≤ W →
        (F.atTime n).quote (s n - a) i = (F.atTime n).quote z i := by
  intro a W
  let y := s M - a
  let Q := F.atTime N
  let P := F.atTime M
  have hw : Q.Decides W := Q.decides_large _ _
  have ha : Q.condExp a = a := Q.condExp_table _
  have hy : P.condExp y = y := by
    have e : P.condExp a = a := by
      rw [← ha, (F.refine hm).fine_coarse, ha]
    rw [show y = s M - a from rfl, map_sub, e]
    exact congrArg (· - a) (hs (le_refl M))
  have ey : Q.condExp y = s N - a := by
    unfold y
    rw [map_sub, ha]
    exact congrArg (· - a) (hs hm)
  refine ⟨P.off W y, ?_, ?_⟩
  · rw [← ey]
    apply (F.refine hm).off_bound W hw hy
    intro i hi
    have lo : |Q.quote (s N) i| ≤ K := by
      by_contra! h
      have z := hi.eq_bot
      rw [inf_eq_left.mpr (Q.cell_le_large _ _ _ h)] at z
      exact Q.positive i (by rw [z]; simp)
    rw [← Q.on_cell y, ey, ← integralOnL_apply, map_sub, integralOnL_apply, integralOnL_apply]
    change (s N).integralOn _ - (Q.table _).integralOn _ = 0
    rw [Q.table_on _ i le_rfl, Observation.clip_eq lo, ← Q.quote_mul (s N) i]
    exact sub_self _
  intro n hn hmn i hi
  have d := ((hw.mono (F.refine hn)) i).resolve_left hi
  have eq := P.off_on hy (hw.mono (F.refine hm)) d
  rw [Observation.quote, Observation.quote, eq]
  have e : (F.atTime n).condExp y = s n - a := by
    unfold y
    rw [map_sub, hs hmn, ← ha, (F.refine hn).fine_coarse]
  rw [← e, Observation.on_cell]

variable (F : ObservationFiltration μ)

/-- Reports from N onward whose quotes miss the price of x by more than t. -/
def deviations (s : ℕ → L¹ₗ μ) (x : L¹ₗ μ) (t : ℝ) (N : ℕ) : X :=
  σSup fun j => (F.atTime (N+j)).large (s (N+j) - x) t

omit [IsFiniteValuation μ] in
theorem le_deviations (s : ℕ → L¹ₗ μ) (x : L¹ₗ μ) (t : ℝ) {N n : ℕ} (hn : N ≤ n)
    (i : (F.atTime n).Index)
    (hi : t < |(F.atTime n).quote (s n) i - (F.atTime n).quote x i|) :
    (F.atTime n).cell i ≤ F.deviations s x t N := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  apply le_trans _ (le_σSup (fun j => (F.atTime (N+j)).large (s (N+j) - x) t) j)
  apply Observation.cell_le_large
  unfold Observation.quote at *
  rw [← integralOnL_apply, map_sub, sub_div]
  exact hi

variable {F}

private theorem Martingale.tail_bound (hs : F.Martingale s) {K t δ : ℝ} (hk : 0 < K)
    (ht : 0 < t) (hd : 0 < δ) (x : L¹ₗ μ) (N : ℕ) (b : ‖s N‖ < K * δ)
    (small : let a := (F.atTime N).capped K (s N)
             ‖a - x‖ < t * δ ∧ ∀ m ≥ N, ‖s m - a‖ < ‖s N - a‖ + t * δ) :
    (μ (F.deviations s x (2*t) N)).toReal ≤ 3 * δ := by
  let a := (F.atTime N).capped K (s N)
  let W := (F.atTime N).large (s N) K
  let V := fun j => (F.atTime (N+j)).large (s (N+j) - x) (2*t)
  have cost {y : L¹ₗ μ} (e : ‖y‖ < t * δ) : (μ (F.maximal y t)).toReal < δ :=
    lt_of_mul_lt_mul_left ((F.maximal_le y t).trans_lt e) ht.le
  have w : (μ W).toReal < δ :=
    (mass_mono (le_σSup (fun n => (F.atTime n).large (s N) K) N)).trans_lt
      (lt_of_mul_lt_mul_left ((F.maximal_le (s N) K).trans_lt b) hk.le)
  have c : (μ (F.maximal (a - x) t)).toReal < δ := cost small.1
  change (μ (σSup V)).toReal ≤ _
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 3 * δ),
    ENNReal.ofReal_toReal (μ.measure_ne_top _), σSup_eq_σSup_partialSup,
    μ.σcontinuous (partialSup_mono V)]
  apply iSup_le
  intro m
  obtain ⟨z, hz, he⟩ := hs.horizon (K := K) (Nat.le_add_right N m)
  have zc := cost (y := z) (by linarith only [hz, small.2 (N+m) (Nat.le_add_right N m)])
  have cover : partialSup V m ≤ W ⊔ F.maximal (a - x) t ⊔ F.maximal z t := by
    apply Finset.sup_le
    intro j hj
    apply Finset.sup_le
    intro i hi
    let P := F.atTime (N+j)
    by_cases e : P.cell i ≤ W
    · exact (e.trans le_sup_left).trans le_sup_left
    have eq : P.quote (s (N+j) - x) i = P.quote z i + P.quote (a - x) i := by
      rw [← he (N+j) (by omega) (by simp at hj; omega) i e]
      unfold Observation.quote
      simp only [← integralOnL_apply, map_sub, sub_div]
      ring
    have g : 2*t < |P.quote (s (N+j) - x) i| := (Finset.mem_filter.mp hi).2
    rw [eq] at g
    have high (y : L¹ₗ μ) (h : t < |P.quote y i|) : P.cell i ≤ F.maximal y t :=
      (P.cell_le_large _ _ _ h).trans (le_σSup (fun n => (F.atTime n).large y t) (N+j))
    rcases lt_or_ge t |P.quote z i| with h|h
    · exact (high z h).trans le_sup_right
    have h' : t < |P.quote (a-x) i| := by linarith [abs_add_le (P.quote z i) (P.quote (a-x) i)]
    exact ((high _ h').trans le_sup_right).trans le_sup_left
  rw [← ENNReal.ofReal_toReal (μ.measure_ne_top (partialSup V m))]
  apply ENNReal.ofReal_le_of_le_toReal
  rw [ENNReal.toReal_ofReal (by positivity)]
  refine (mass_mono cover).trans ((mass_join _ _).trans ?_)
  linarith only [w, c, zc, mass_join (μ := μ) W (F.maximal (a - x) t)]

variable (F)

/-- Almost uniform convergence tested by finite observations. Even if a
later report refines round n, the quote of x there must approximate the
round n value. A single exceptional open works for every accuracy. -/
def AlmostUniformly (s : ℕ → L¹ₗ μ) (x : L¹ₗ μ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ U : X, (μ U).toReal < δ ∧ ∀ t : ℝ, 0 < t → ∃ N : ℕ,
    ∀ n ≥ N, ∀ m ≥ n, ∀ i, ¬ (F.atTime m).cell i ≤ U →
      |(F.atTime m).quote (s n) i - (F.atTime m).quote x i| < t

variable {F}

theorem Martingale.quote_parent (hs : F.Martingale s) {n m : ℕ} (h : n ≤ m)
    (i : (F.atTime m).Index) :
    (F.atTime m).quote (s n) i = (F.atTime n).quote (s n) ((F.refine h).parent i) := by
  have e := (F.refine h).quote_table ((F.atTime n).quote (s n)) i
  rwa [← Observation.condExp_apply, hs (le_refl n)] at e

/-- The projection of a prize stabilizes even when tested on later cells. -/
theorem prices_almostUniformly (F : ObservationFiltration μ) (x : L¹ₗ μ) :
    F.AlmostUniformly (F.prices x) x := by
  intro δ hd
  obtain ⟨U, hu, h⟩ := F.almost_uniform x hd
  refine ⟨U, hu, fun t ht => ?_⟩
  obtain ⟨N, hn⟩ := h (t / 2) (half_pos ht)
  have aux (n : ℕ) (e : N ≤ n) (i : (F.atTime n).Index) (hi : ¬ (F.atTime n).cell i ≤ U) :
      |(F.atTime n).quote x i - (F.atTime n).quote (F.prices x N) i| < t / 2 := by
    rw [(F.martingale_prices x).quote_parent e, prices, Observation.quote_condExp]
    exact hn n e i hi
  refine ⟨N, fun n en m em i hi => ?_⟩
  have b := aux n en ((F.refine em).parent i) (fun he => hi (((F.refine em).le_parent i).trans he))
  have a : |(F.atTime m).quote (F.prices x n) i -
      (F.atTime m).quote (F.prices x N) i| < t / 2 := by
    rw [(F.martingale_prices x).quote_parent em]
    have e : (F.atTime m).quote (F.prices x N) i =
        (F.atTime n).quote (F.prices x N) ((F.refine em).parent i) := by
      have eq := (F.refine em).quote_table ((F.atTime n).quote (F.prices x N)) i
      rw [← Observation.condExp_apply, prices, (F.refine en).fine_coarse] at eq
      exact eq
    rw [e, prices, Observation.quote_condExp]
    exact b
  rw [abs_sub_comm]
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add (aux m (en.trans em) i hi)
    (by rwa [abs_sub_comm] : |(F.atTime m).quote (F.prices x N) i -
      (F.atTime m).quote (F.prices x n) i| < t / 2)).trans_eq (add_halves t))

/-- Almost sure martingale convergence from an L¹ bound alone. The
limit is integrable and belongs to the limiting observation space. -/
theorem Martingale.almost_sure (hs : F.Martingale s) {B : ℝ} (hb : ∀ n, ‖s n‖ ≤ B) :
    ∃ x : L¹ₗ μ, ‖x‖ ≤ B ∧ F.condExp x = x ∧ F.AlmostUniformly s x := by
  obtain ⟨x, bx, fx, anchor⟩ := hs.exists_anchor hb
  refine ⟨x, bx, fx, fun δ hd => ?_⟩
  have step (k : ℕ) (r : ℝ) (hr : 0 < r) :
      ∃ V, (μ V).toReal < r ∧ ∃ N, F.deviations s x (1 / (k + 1 : ℝ)) N ≤ V := by
    let t := 1 / (k + 1 : ℝ) / 2
    have ht : 0 < t := by unfold t; positivity
    have d : 0 < r / 4 := by positivity
    obtain ⟨K, N, hK, _, e⟩ := anchor (B / (r / 4)) (t * (r / 4)) (mul_pos ht d)
    have hk : 0 < K := (div_nonneg ((norm_nonneg _).trans (hb 0)) d.le).trans_lt hK
    have bound := hs.tail_bound hk ht d x N ((hb N).trans_lt ((div_lt_iff₀ d).mp hK)) e
    refine ⟨_, bound.trans_lt (by linarith : 3 * (r / 4) < r), N, ?_⟩
    rw [show 2 * t = 1 / (k + 1 : ℝ) by unfold t; ring]
  obtain ⟨V, hv, close⟩ := small_union (μ := μ) (half_pos hd) _ step
  obtain ⟨W, hw, stable⟩ := F.prices_almostUniformly x _ (half_pos hd)
  refine ⟨V ⊔ W, (mass_join _ _).trans_lt ((add_lt_add hv hw).trans_eq (add_halves _)),
    fun t ht => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos ht)
  obtain ⟨U, hu, N, hn⟩ := close k
  obtain ⟨M, hm⟩ := stable _ (half_pos ht)
  refine ⟨max N M, fun n en m em i hi => ?_⟩
  obtain ⟨a, b⟩ := max_le_iff.mp en
  have e := hm n b m em i (fun h => hi (h.trans le_sup_right))
  have near : |(F.atTime m).quote (s n) i -
      (F.atTime m).quote (F.prices x n) i| < t / 2 := by
    rw [hs.quote_parent em, (F.martingale_prices x).quote_parent em, prices,
      Observation.quote_condExp]
    refine lt_of_le_of_lt (le_of_not_gt fun g => hi ?_) hk
    exact ((F.refine em).le_parent i).trans
      ((F.le_deviations s x _ a _ g).trans (hn.trans (hu.trans le_sup_left)))
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add near e).trans_eq (add_halves _))

private theorem norm_small_off {P : Observation μ} {y : L¹ₗ μ} {K t : ℝ}
    (hk : 0 ≤ K) (ht : 0 < t) (U : X)
    (h : ∀ i, ¬ P.cell i ≤ U → |P.quote y i| < t) :
    ‖P.capped K y‖ ≤ t * (μ ⊤).toReal + K * (μ U).toReal := by
  have sum : ∑ i, (μ (P.cell i ⊓ U)).toReal = (μ U).toReal := by
    rw [← ENNReal.toReal_sum (fun _ _ => μ.measure_ne_top _)]
    apply congrArg ENNReal.toReal
    simpa only [restrict_apply, inf_comm U, inf_top_eq, top_inf_eq] using P.sum_mass (μ.restrict U)
  rw [Observation.capped, Observation.norm_table, ← P.weight_sum, ← sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases e : P.cell i ≤ U
  · rw [inf_eq_left.mpr e]
    exact (mul_le_mul_of_nonneg_right (Observation.abs_clip hk _) (P.weight_pos i).le).trans
      (le_add_of_nonneg_left (mul_nonneg ht.le (P.weight_pos i).le))
  apply le_trans _ (le_add_of_nonneg_right (mul_nonneg hk ENNReal.toReal_nonneg))
  apply mul_le_mul_of_nonneg_right _ (P.weight_pos i).le
  rcases le_total K t with b | b
  · exact (Observation.abs_clip hk _).trans b
  rw [Observation.clip_eq ((h i e).le.trans b)]
  exact (h i e).le

/-- Reports can only distinguish limits up to the final projection. -/
theorem AlmostUniformly.unique {x y : L¹ₗ μ} (hx : F.AlmostUniformly s x)
    (hy : F.AlmostUniformly s y) : F.condExp x = F.condExp y := by
  by_contra ne
  let d := x - y
  let ε := ‖F.condExp d‖ / 4
  have he : 0 < ε := by
    have h : F.condExp d ≠ 0 := by rw [show d = x - y from rfl, map_sub]; exact sub_ne_zero.mpr ne
    exact div_pos (norm_pos_iff.mpr h) (by norm_num)
  obtain ⟨K, hk, clip⟩ := Observation.uniform_clip d he
  let r := ε / (K + 1)
  have hr : 0 < r := div_pos he (by positivity)
  have kr : K * r < ε := by
    have e : (K + 1) * r = ε := mul_div_cancel₀ _ (by positivity)
    linarith
  let t := ε / ((μ ⊤).toReal + 1)
  have ht : 0 < t := div_pos he (by positivity)
  have mt : t * (μ ⊤).toReal < ε := by
    have e : t * ((μ ⊤).toReal + 1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨U, hu, a⟩ := hx _ (half_pos hr)
  obtain ⟨V, hv, b⟩ := hy _ (half_pos hr)
  obtain ⟨N, hn⟩ := a _ (half_pos ht)
  obtain ⟨M, hm⟩ := b _ (half_pos ht)
  have bound : ‖F.condExp d‖ ≤ 3 * ε := by
    apply le_of_tendsto (F.tendsto_condExp d).norm
    filter_upwards [eventually_ge_atTop N, eventually_ge_atTop M] with n en em
    let P := F.atTime n
    have localBound (i : P.Index) (hi : ¬ P.cell i ≤ U ⊔ V) : |P.quote (P.condExp d) i| < t := by
      have l := hn n en n le_rfl i fun e => hi (e.trans le_sup_left)
      have g := hm n em n le_rfl i fun e => hi (e.trans le_sup_right)
      rw [abs_sub_comm] at l
      rw [P.quote_condExp, show P.quote d i = P.quote x i - P.quote y i from by
        unfold d Observation.quote
        rw [← integralOnL_apply, map_sub, sub_div]; rfl]
      exact (abs_sub_le _ _ _).trans_lt ((add_lt_add l g).trans_eq (add_halves _))
    have c := clip P
    rw [dist_eq_norm] at c
    have sU : (μ (U ⊔ V)).toReal ≤ r :=
      (mass_join _ _).trans ((add_le_add hu.le hv.le).trans (add_halves _).le)
    change ‖P.condExp d‖ ≤ 3 * ε
    linarith only [norm_small_off hk ht _ localBound, c,
      norm_sub_norm_le (P.condExp d) (P.capped K (P.condExp d)), kr, mt,
      mul_le_mul_of_nonneg_left sU hk]
  change ‖F.condExp d‖ ≤ 3 * (‖F.condExp d‖ / 4) at bound
  unfold ε at he
  linarith

theorem Martingale.existsUnique_limit (hs : F.Martingale s) {B : ℝ} (hb : ∀ n, ‖s n‖ ≤ B) :
    ∃! x : L¹ₗ μ, F.condExp x = x ∧ F.AlmostUniformly s x := by
  obtain ⟨x, _, fx, hx⟩ := hs.almost_sure hb
  exact ⟨x, ⟨fx, hx⟩, fun _ h => h.1.symm.trans ((h.2.unique hx).trans fx)⟩

/-- Uniform integrability is precisely what upgrades the almost sure
limit to a limit in norm. -/
theorem Martingale.tendsto_iff_uniform (hs : F.Martingale s) {x : L¹ₗ μ}
    (fx : F.condExp x = x) (hx : F.AlmostUniformly s x) :
    Tendsto s atTop (𝓝 x) ↔ F.UniformlyIntegrable s := by
  constructor
  · intro h
    apply hs.uniform_iff.mpr
    refine ⟨x, ?_⟩
    funext m
    exact tendsto_nhds_unique ((F.atTime m).condExp.continuous.continuousAt.tendsto.comp h)
      (tendsto_const_nhds.congr' ((eventually_ge_atTop m).mono fun n hn => (hs hn).symm))
  intro hu
  obtain ⟨y, rfl⟩ := hs.uniform_iff.mp hu
  have e := (F.prices_almostUniformly y).unique hx
  rw [fx] at e
  simpa only [e] using F.tendsto_condExp y

end ObservationFiltration
end
end LocaleLean.Integration
