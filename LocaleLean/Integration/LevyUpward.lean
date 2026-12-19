/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.Martingale
import LocaleLean.LowerReals.Approximation

/-! # Recovering a signed prize from increasing information

One finite staircase below the sum of the two accounts controls the
clipping error simultaneously for every observation. To recognize the
limit, it suffices that the observable events generate all opens by
countable joins.
-/

open scoped LocaleIntegral ENNReal Topology
namespace LocaleLean.Integration
open LowerFunction SigmaValuation SignedLayer Filter SigmaCompleteLattice
noncomputable section
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]

namespace Observation

private theorem staircase_bound (f : 𝓛₊ X) (a : ℚ) (l : List ℚ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ V, ((staircase f a l •ₗ μ) V).toReal ≤ K * (μ V).toReal := by
  induction l generalizing a with
  | nil => exact ⟨0, le_rfl, by simp [staircase]⟩
  | cons b l ih =>
    obtain ⟨K, hk, h⟩ := ih b
    refine ⟨K + (ENNReal.ofReal ((b - a : ℚ) : ℝ)).toReal,
      add_nonneg hk ENNReal.toReal_nonneg, fun V => ?_⟩
    rw [staircase, layerValuation_add, add_mul]
    refine ENNReal.toReal_add_le.trans (add_le_add (h V) ?_)
    rw [layerValuation_apply, layerIntegral_step, restrict_apply, ENNReal.toReal_mul]
    exact mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono (μ.measure_ne_top V) (μ.mono inf_le_left)) ENNReal.toReal_nonneg

omit [IsFiniteValuation μ] in
private theorem sum_real (P : Observation μ) (f : 𝓛₊ X) (hf : (∫ₗ f ∂μ) ≠ ⊤) :
    ∑ i, ((f •ₗ μ) (P.cell i)).toReal = (∫ₗ f ∂μ).toReal := by
  have fin : (f •ₗ μ) ⊤ ≠ ⊤ := by rwa [layerValuation_top]
  rw [← ENNReal.toReal_sum (fun i _ => ne_top_of_le_ne_top fin ((f •ₗ μ).le_map_top _)),
    P.sum_mass, layerValuation_top]

private theorem clip_error {x w K u v : ℝ} (hk : 0 ≤ K)
    (hx : |x * w| ≤ u) (hv : v ≤ K * w) (hvu : v ≤ u) :
    |x - clip K x| * w ≤ u - v := by
  obtain ⟨lo, hi⟩ := abs_le.mp hx
  unfold clip
  rcases le_total K x with h|h
  · rw [min_eq_left h, max_eq_right (by linarith : -K ≤ K), abs_of_nonneg (sub_nonneg.mpr h)]
    linarith
  rw [min_eq_right h]
  rcases le_total x (-K) with e|e
  · rw [max_eq_left e, abs_of_nonpos (sub_nonpos.mpr e)]
    linarith
  rw [max_eq_right e, sub_self, abs_zero, zero_mul]
  exact sub_nonneg.mpr hvu

theorem uniform_clip (s : L¹ₗ μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ P : Observation μ,
      dist (P.condExp s) (P.capped K (P.condExp s)) < ε := by
  induction s using Quotient.inductionOn with
  | _ p =>
    let f := p.pos + p.neg
    have hf : (∫ₗ f ∂μ) ≠ ⊤ := by
      rw [show f = p.pos + p.neg from rfl, layerIntegral_add]
      exact ENNReal.add_ne_top.mpr ⟨p.pos_fin, p.neg_fin⟩
    obtain ⟨L, _, hm, he⟩ := f.exists_staircase
    have ht := tendsto_atTop_iSup ((layerIntegral_mono μ).comp hm)
    simp only [Function.comp_def, ← layerIntegral_supSeq μ hm, he] at ht
    obtain ⟨n, hn⟩ := (((ENNReal.tendsto_toReal hf).comp ht).eventually
      (lt_mem_nhds (sub_lt_self _ hε))).exists
    let g := staircase f 0 (L n)
    have hgf : g ≤ f := (le_supSeq _ n).trans he.le
    have hg := ne_top_of_le_ne_top hf (layerIntegral_mono μ hgf)
    obtain ⟨K, hk, hK⟩ := staircase_bound (μ := μ) f 0 (L n)
    refine ⟨K, hk, fun P => ?_⟩
    change dist (P.condExp (SignedLayer.mk p)) (P.capped K (P.condExp (SignedLayer.mk p))) < ε
    simp only [capped, quote_condExp]
    rw [condExp_apply, dist_eq_norm, ← table_sub, norm_table]
    have err : (∫ₗ f ∂μ).toReal - (∫ₗ g ∂μ).toReal < ε := sub_lt_comm.mp hn
    rw [← P.sum_real f hf, ← P.sum_real g hg, ← Finset.sum_sub_distrib] at err
    refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ => ?_) err
    refine clip_error hk ?_ (hK _) ?_
    · rw [quote_mul]
      change |p.integralOn _| ≤ _
      rw [IntegrablePair.integralOn, show f = p.pos + p.neg from rfl, layerValuation_add,
        ENNReal.toReal_add (p.pos_fin_on _) (p.neg_fin_on _)]
      exact abs_sub_le_iff.mpr ⟨by linarith [ENNReal.toReal_nonneg (a := (p.neg •ₗ μ) (P.cell i))],
        by linarith [ENNReal.toReal_nonneg (a := (p.pos •ₗ μ) (P.cell i))]⟩
    · apply ENNReal.toReal_mono
      · exact ne_top_of_le_ne_top (by rwa [layerValuation_top] : (f •ₗ μ) ⊤ ≠ ⊤)
          ((f •ₗ μ).le_map_top _)
      exact layerIntegral_mono _ hgf

end Observation

omit [IsFiniteValuation μ] in
theorem SignedLayer.tendsto_integralOn (s : L¹ₗ μ) {V : ℕ → X} (hm : Monotone V) :
    Tendsto (fun n => s.integralOn (V n)) atTop (𝓝 (s.integralOn (σSup V))) := by
  have aux (ρ : SigmaValuation X) (h : ρ (σSup V) ≠ ⊤) :
      Tendsto (fun n => (ρ (V n)).toReal) atTop (𝓝 (ρ (σSup V)).toReal) := by
    apply (ENNReal.tendsto_toReal h).comp
    rw [ρ.σcontinuous hm]
    exact tendsto_atTop_iSup (ρ.mono.comp hm)
  induction s using Quotient.inductionOn with
  | _ p => exact (aux _ (p.pos_fin_on _)).sub (aux _ (p.neg_fin_on _))

namespace ObservationFiltration
variable (F : ObservationFiltration μ)

theorem uniform_prices (x : L¹ₗ μ) : F.UniformlyIntegrable (F.prices x) := by
  intro ε hε
  obtain ⟨K, hk, h⟩ := Observation.uniform_clip x hε
  exact ⟨K, hk, fun n => h (F.atTime n)⟩

theorem prices_converge (x : L¹ₗ μ) :
    ∃ y, Tendsto (F.prices x) atTop (𝓝 y) ∧ F.prices y = F.prices x :=
  (F.martingale_prices x).converges (F.uniform_prices x)

theorem Martingale.uniform_iff {F : ObservationFiltration μ} {s : ℕ → L¹ₗ μ}
    (hs : F.Martingale s) : F.UniformlyIntegrable s ↔ ∃ x, F.prices x = s := by
  constructor
  · intro hu
    obtain ⟨x, _, hx⟩ := hs.converges hu
    exact ⟨x, hx⟩
  · rintro ⟨x, rfl⟩
    exact F.uniform_prices x

private def limit (x : L¹ₗ μ) := (F.prices_converge x).choose

private theorem tendsto_limit (x : L¹ₗ μ) :
    Tendsto (F.prices x) atTop (𝓝 (F.limit x)) := (F.prices_converge x).choose_spec.1

/-- Conditional expectation given all the reports together. -/
def condExp : L¹ₗ μ →L[ℝ] L¹ₗ μ :=
  LinearMap.mkContinuous
    { toFun := F.limit
      map_add' := by
        intro x y
        apply tendsto_nhds_unique (F.tendsto_limit _)
        unfold prices
        simpa only [prices, map_add] using (F.tendsto_limit x).add (F.tendsto_limit y)
      map_smul' := by
        intro r x
        apply tendsto_nhds_unique (F.tendsto_limit _)
        unfold prices
        simpa only [prices, map_smul, RingHom.id_apply] using (F.tendsto_limit x).const_smul r }
    1 (fun x => by
      rw [one_mul]
      exact le_of_tendsto ((F.tendsto_limit x).norm)
        (Eventually.of_forall fun n => (F.atTime n).norm_condExp_le x))

theorem tendsto_condExp (x : L¹ₗ μ) :
    Tendsto (F.prices x) atTop (𝓝 (F.condExp x)) := F.tendsto_limit x

theorem norm_condExp_le (x : L¹ₗ μ) : ‖F.condExp x‖ ≤ ‖x‖ :=
  le_of_tendsto (F.tendsto_condExp x).norm
    (Eventually.of_forall fun n => (F.atTime n).norm_condExp_le x)

@[simp] theorem prices_condExp (x : L¹ₗ μ) : F.prices (F.condExp x) = F.prices x :=
  (F.prices_converge x).choose_spec.2

@[simp] theorem condExp_condExp (x : L¹ₗ μ) : F.condExp (F.condExp x) = F.condExp x :=
  tendsto_nhds_unique (F.tendsto_condExp _) (by rw [prices_condExp]; exact F.tendsto_condExp _)

@[simp] theorem condExp_price (x : L¹ₗ μ) (m : ℕ) : F.condExp (F.prices x m) = F.prices x m :=
  tendsto_nhds_unique (F.tendsto_condExp _) (tendsto_const_nhds.congr'
    ((eventually_ge_atTop m).mono fun _ h => ((F.refine h).fine_coarse x).symm))

/-- An observable open can be certified at some finite stage, which can
vary across its countably many pieces. -/
def Observable (U : X) : Prop :=
  ∃ V : ℕ → X, σSup V = U ∧ ∀ i, ∃ n, (F.atTime n).Decides (V i)

def Generates : Prop := ∀ U, F.Observable U

omit [IsFiniteValuation μ] in
theorem Observable.approx {F : ObservationFiltration μ} {U : X} (h : F.Observable U) :
    ∃ V : ℕ → X, Monotone V ∧ σSup V = U ∧ ∀ i, ∃ n, (F.atTime n).Decides (V i) := by
  obtain ⟨V, rfl, h⟩ := h
  have obs (i : ℕ) : ∃ n, (F.atTime n).Decides (partialSup V i) := by
    induction i with
    | zero => exact ⟨0, fun _ => Or.inr (by simp)⟩
    | succ i ih =>
      obtain ⟨m, hm⟩ := ih
      obtain ⟨n, hn⟩ := h i
      rw [partialSup_succ]
      exact ⟨max n m, (hn.mono (F.refine (le_max_left _ _))).sup
        (hm.mono (F.refine (le_max_right _ _)))⟩
  exact ⟨partialSup V, partialSup_mono V, (σSup_eq_σSup_partialSup V).symm, obs⟩

theorem integralOn_condExp (x : L¹ₗ μ) {U : X} (h : F.Observable U) :
    (F.condExp x).integralOn U = x.integralOn U := by
  obtain ⟨V, hm, rfl, obs⟩ := h.approx
  apply tendsto_nhds_unique ((F.condExp x).tendsto_integralOn hm)
  refine (x.tendsto_integralOn hm).congr' (Eventually.of_forall fun i => ?_)
  obtain ⟨n, hn⟩ := obs i
  dsimp only
  rw [← (F.atTime n).integralOn_condExp x hn, ← (F.atTime n).integralOn_condExp (F.condExp x) hn]
  exact congrArg (fun s : L¹ₗ μ => s.integralOn (V i))
    (congrFun (F.prices_condExp x) n).symm

/-- Among classes fixed by the limiting projection, the integrals on
observable opens determine the conditional expectation uniquely. -/
theorem unique (x y : L¹ₗ μ) (hy : F.condExp y = y)
    (he : ∀ U, F.Observable U → y.integralOn U = x.integralOn U) : F.condExp x = y := by
  have eq : F.prices x = F.prices y := by
    funext n
    apply (F.atTime n).unique
    · exact (F.atTime n).condExp_condExp y
    intro i
    rw [prices, Observation.on_cell]
    exact he _ ⟨fun _ => (F.atTime n).cell i, σSup_const _,
      fun _ => ⟨n, (F.atTime n).self_refines.decides i⟩⟩
  exact (tendsto_nhds_unique (F.tendsto_condExp x)
    (by rw [eq]; exact F.tendsto_condExp y)).trans hy

/-- Lévy's upward theorem for generating observations. -/
theorem tendsto_prices (gen : F.Generates) (x : L¹ₗ μ) :
    Tendsto (F.prices x) atTop (𝓝 x) := by
  have e : F.condExp x = x := SignedLayer.ext fun U => F.integralOn_condExp x (gen U)
  simpa only [e] using F.tendsto_condExp x

end ObservationFiltration
end
end LocaleLean.Integration
