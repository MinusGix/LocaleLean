/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.NullStructure
import LocaleLean.Integration.Observation

/-! # An L¹ indicator for every sublocale

The map from sublocales to L¹ forgets the internal geometry of null
regions. On a fitted base the cost of the indicator is exactly the outer
mass, even for sublocales with no positive open certificate.
-/

open scoped LocaleIntegral ENNReal Topology
namespace LocaleLean.Integration
open SigmaValuation SigmaSublocale Filter
noncomputable section
variable {X : Type*} [SigmaFrame X] (μ : SigmaValuation X) [IsFiniteValuation μ]
  (fit : IsFitted X)

/-- Real-valued outer mass for finite laws. -/
def subMass (A : SigmaSublocale X) : ℝ := (μ.outerSub A).toReal

namespace subMass
variable {A B : SigmaSublocale X}

theorem finite (T : SigmaSublocale X) : μ.outerSub T ≠ ⊤ :=
  ne_top_of_le_ne_top (μ.measure_ne_top _) (μ.outerSub_le_top T)

omit [IsFiniteValuation μ] in
theorem nonneg (T : SigmaSublocale X) : 0 ≤ subMass μ T := ENNReal.toReal_nonneg

theorem mono (h : A ≤ B) : subMass μ A ≤ subMass μ B :=
  ENNReal.toReal_mono (finite μ _) (μ.outerSub_mono h)

omit [IsFiniteValuation μ] in
@[simp] theorem bot : subMass μ ⊥ = 0 := by simp [subMass, outerSub_bot]

omit [IsFiniteValuation μ] in
@[simp] theorem top : subMass μ ⊤ = (μ ⊤).toReal := by rw [subMass, outerSub_top]

omit [IsFiniteValuation μ] in
@[simp] theorem opened (U : X) : subMass μ (openSub U) = (μ U).toReal := by
  rw [subMass, outerSub_openSub]

include fit in
theorem modular (A B : SigmaSublocale X) :
    subMass μ A + subMass μ B = subMass μ (A ⊔ B) + subMass μ (A ⊓ B) := by
  unfold subMass
  rw [← ENNReal.toReal_add (finite μ _) (finite μ _), μ.outerSub_modular fit,
    ENNReal.toReal_add (finite μ _) (finite μ _)]

include fit in
theorem disjoint (h : Disjoint A B) : subMass μ (A ⊔ B) = subMass μ A + subMass μ B := by
  rw [modular μ fit, h.eq_bot, bot, add_zero]

include fit in
theorem split (T : SigmaSublocale X) (c : IsCompl A B) :
    subMass μ (T ⊓ A) + subMass μ (T ⊓ B) = subMass μ T := by
  rw [← disjoint μ fit (c.disjoint.mono inf_le_right inf_le_right),
    ← inf_sup_left, c.sup_eq_top, inf_top_eq]

include fit in
theorem difference (U V : X) :
    subMass μ (openSub U ⊓ closedSub V) = (μ U).toReal - (μ (U ⊓ V)).toReal := by
  have h := split μ fit (openSub U) (openSub_isCompl_closedSub V)
  rw [← openSub_inf, opened, opened] at h
  exact eq_sub_of_add_eq (by rwa [add_comm])

theorem approx (T : SigmaSublocale X) {ε : ℝ} (he : 0 < ε) :
    ∃ U, T ≤ openSub U ∧ (μ U).toReal < subMass μ T + ε := by
  have lt : μ.outerSub T < ENNReal.ofReal (subMass μ T + ε) := by
    rw [← ENNReal.ofReal_toReal (finite μ T)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [nonneg μ T])).mpr
      (lt_add_of_pos_right _ he)
  obtain ⟨U, h⟩ := iInf_lt_iff.mp lt
  obtain ⟨le, small⟩ := iInf_lt_iff.mp h
  exact ⟨U, le, ENNReal.toReal_lt_of_lt_ofReal small⟩

end subMass

namespace SignedLayer

include fit in
private theorem diff_on (U V W : X) :
    (event μ U - event μ (U ⊓ V)).integralOn W =
      subMass μ (openSub U ⊓ closedSub V ⊓ openSub W) := by
  rw [inf_right_comm (openSub U), ← openSub_inf, subMass.difference μ fit,
    ← integralOnL_apply, map_sub, integralOnL_apply, integralOnL_apply, integralOn_event,
    integralOn_event, inf_right_comm U V W]

include fit in
/-- The cost bound can require presentations with some losses. -/
theorem norm_event_diff_le (U V : X) :
    ‖event μ U - event μ (U ⊓ V)‖ ≤ subMass μ (openSub U ⊓ closedSub V) := by
  apply le_of_forall_pos_le_add
  intro ε he
  let D := openSub U ⊓ closedSub V
  obtain ⟨W, le, cheap⟩ := subMass.approx μ D (half_pos he)
  have eq : openSub (U ⊓ W) ⊓ closedSub V = D := by
    rw [openSub_inf, inf_right_comm]
    exact inf_eq_left.mpr le
  have rep : event μ U - event μ (U ⊓ V) =
      event μ (U ⊓ W) - event μ ((U ⊓ W) ⊓ V) := by
    apply SignedLayer.ext
    intro A
    rw [diff_on μ fit, diff_on μ fit, eq]
  rw [rep]
  have d := subMass.difference μ fit (U ⊓ W) V
  rw [eq] at d
  have b := ENNReal.toReal_mono (μ.measure_ne_top W) (μ.mono (inf_le_right : U ⊓ W ≤ W))
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_event_le _) (norm_event_le _)).trans
  change _ ≤ subMass μ D + ε
  linarith

include fit in
theorem dist_event_of_le {U V : X} (le : V ≤ U) :
    dist (event μ U) (event μ V) ≤ (μ U).toReal - (μ V).toReal := by
  have h := norm_event_diff_le μ fit U V
  rwa [subMass.difference μ fit, inf_eq_right.mpr le, ← dist_eq_norm] at h

include fit in
/-- Approximate from the outside by a decreasing sequence of old opens. -/
theorem exists_subEvent (Z : SigmaSublocale X) :
    ∃ x : L¹ₗ μ, ‖x‖ ≤ subMass μ Z ∧
      ∀ V, x.integralOn V = subMass μ (Z ⊓ openSub V) := by
  choose W inside cheap using fun n : ℕ =>
    subMass.approx μ Z (show 0 < 1 / (n + 1 : ℝ) by positivity)
  let U : ℕ → X := Nat.rec (W 0) fun n A => A ⊓ W (n+1)
  have step (n : ℕ) : U (n+1) = U n ⊓ W (n+1) := rfl
  have anti : Antitone U := antitone_nat_of_succ_le fun i => (step i).le.trans inf_le_left
  have sub (n : ℕ) : Z ≤ openSub (U n) := by
    induction n with
    | zero => exact inside 0
    | succ n ih => rw [step, openSub_inf]; exact le_inf ih (inside _)
  have lo (n) : subMass μ Z ≤ (μ (U n)).toReal := by
    rw [← subMass.opened]
    exact subMass.mono μ (sub n)
  have hi (n) : (μ (U n)).toReal < subMass μ Z + 1 / (n + 1 : ℝ) := by
    have le : U n ≤ W n := by
      cases n with
      | zero => exact le_rfl
      | succ i => rw [step]; exact inf_le_right
    exact (ENNReal.toReal_mono (μ.measure_ne_top _) (μ.mono le)).trans_lt (cheap n)
  have cc : CauchySeq (fun n => event μ (U n)) := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε he
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt he
    refine ⟨n, fun m hm => ?_⟩
    rw [dist_comm]
    exact (dist_event_of_le μ fit (anti hm)).trans_lt (by linarith [lo m, hi n])
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete cc
  refine ⟨x, ?_, fun V => ?_⟩
  · apply le_of_forall_pos_le_add
    intro ε he
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt he
    apply le_of_tendsto hx.norm
    filter_upwards [eventually_ge_atTop n] with m hm
    exact (norm_event_le _).trans ((ENNReal.toReal_mono (μ.measure_ne_top _) (μ.mono
      (anti hm))).trans (by linarith [hi n]))
  apply tendsto_nhds_unique ((integralOnL μ V).continuous.continuousAt.tendsto.comp hx)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt he
  filter_upwards [eventually_ge_atTop n] with m hm
  change dist ((event μ (U m)).integralOn V) _ < ε
  rw [integralOn_event, ← subMass.opened, openSub_inf, Real.dist_eq, abs_of_nonneg
    (sub_nonneg.mpr (subMass.mono μ (inf_le_inf_right _ (sub m))))]
  have a := subMass.split μ fit (openSub (U m)) (openSub_isCompl_closedSub V)
  rw [subMass.opened] at a
  have b := subMass.split μ fit Z (openSub_isCompl_closedSub V)
  have d := subMass.mono μ (inf_le_inf_right (closedSub V) (sub m))
  have e := ENNReal.toReal_mono (μ.measure_ne_top _) (μ.mono (anti hm))
  linarith only [a, b, d, e, hi n, hn]

/-- A signed ticket priced by restriction to a sublocale. -/
def subEvent (Z : SigmaSublocale X) : L¹ₗ μ := (exists_subEvent μ fit Z).choose

theorem integralOn_subEvent (Z : SigmaSublocale X) (V : X) :
    (subEvent μ fit Z).integralOn V = subMass μ (Z ⊓ openSub V) :=
  (exists_subEvent μ fit Z).choose_spec.2 V

theorem norm_subEvent (Z : SigmaSublocale X) : ‖subEvent μ fit Z‖ = subMass μ Z := by
  refine le_antisymm (exists_subEvent μ fit Z).choose_spec.1 ?_
  have h := (subEvent μ fit Z).abs_integralOn_le_norm ⊤
  rwa [integralOn_subEvent, openSub_top, inf_top_eq, abs_of_nonneg (subMass.nonneg _ _)] at h

theorem subEvent_eq_zero_iff (Z : SigmaSublocale X) :
    subEvent μ fit Z = 0 ↔ μ.outerSub Z = 0 := by
  rw [← norm_eq_zero, norm_subEvent, subMass, ENNReal.toReal_eq_zero_iff]
  simp [subMass.finite μ Z]

end SignedLayer
end
end LocaleLean.Integration
