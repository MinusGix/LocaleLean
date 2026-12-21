/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.BiasSeparation
import LocaleLean.Integration.NoAlarm
import LocaleLean.Integration.NullPieces
import LocaleLean.Integration.SurvivingBlocks

/-! # Learning the prices of future observations under misspecification

A report p quotes the iid law with parameter p for a fresh stream.
A single cheap open can separate the truth from every wrong report.
In contrast, two disjoint open answers that settle almost surely have
continuous prices at the true bias, even with no upper bound on waiting.
-/

open Filter TopologicalSpace SigmaCompleteLattice SigmaValuation
open scoped ENNReal Topology
namespace CantorSpace.Learning
open Frequency LocaleLean.Integration.TailLaw Random.CommonSupport
noncomputable section

def price (p : InteriorBias) (U : Streams) : ℝ := (law (toss p) U).toReal

theorem price_le_one (p : InteriorBias) (U : Streams) : price p U ≤ 1 := by
  have h := (law (toss p)).le_map_top U
  rw [IsProbabilityValuation.measure_top] at h
  simpa [price] using ENNReal.toReal_mono ENNReal.one_ne_top h

/-- At least one of the listed randomness conditions holds. -/
def models (S : Set InteriorBias) : SigmaSublocale Streams := ⨆ p : S, randomFor p.val

def mistakes (r : InteriorBias) (k : ℕ) := after (far r (1 / (k + 1 : ℝ)))

theorem decreasing (r : InteriorBias) (k : ℕ) : Antitone (mistakes r k) :=
  after_antitone _

theorem mistakes_null (r : InteriorBias) :
    (law (toss r)).outerSub (exception (mistakes r)) = 0 := by
  apply outerSub_iSup_null
  intro k
  have h := far_null (toss r) (by positivity : 0 < 1 / (k + 1 : ℝ))
  rw [toss_bias] at h
  exact h

theorem wrong_le_exception {p r : InteriorBias} (h : p ≠ r) :
    randomFor p ≤ exception (mistakes r) := by
  have ne : bias (toss r) ≠ bias (toss p) := by
    rw [toss_bias, toss_bias]
    exact fun e => h (Subtype.ext e.symm)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (abs_pos.mpr (sub_ne_zero.mpr ne))
  have a := ran_far (toss r) (toss p) hk
  rw [toss_bias] at a
  exact a.trans (SigmaSublocale.le_iSup
    (fun i => SigmaSublocale.iInf fun N => SigmaSublocale.openSub (mistakes r i N)) k)

theorem models_le_exception {S : Set InteriorBias} {r : InteriorBias} (h : r ∉ S) :
    models S ≤ exception (mistakes r) :=
  iSup_le fun p => wrong_le_exception (fun e => h (e ▸ p.property))

/-- One null bound works even for an uncountable join of alternatives. -/
theorem models_mass (S : Set InteriorBias) (r : InteriorBias) [Decidable (r ∈ S)] :
    (law (toss r)).outerSub (models S) = if r ∈ S then 1 else 0 := by
  split
  · next h =>
      have le : randomFor r ≤ models S := le_iSup
        (fun p : S => randomFor p.val) ⟨r, h⟩
      rw [← IsProbabilityValuation.measure_top (μ := law (toss r))]
      exact le_antisymm (outerSub_le_top _ _)
        ((Random.ran_measure _ opens_isFitted).ge.trans (outerSub_mono _ le))
  · next h =>
      exact le_zero_iff.mp
        ((outerSub_mono _ (models_le_exception h)).trans (mistakes_null r).le)

theorem models_le_iff (S T : Set InteriorBias) : models S ≤ models T ↔ S ⊆ T := by
  classical
  constructor
  · intro h r hr
    by_contra e
    have a := (law (toss r)).outerSub_mono h
    simp [models_mass, hr, e] at a
  · intro h
    exact iSup_le fun p => le_iSup
      (fun q : T => randomFor q.val) ⟨p.val, h p.property⟩

/-- An open observation excluding all models of a nonempty class is empty. -/
theorem no_finite_refutation {S : Set InteriorBias} (h : S.Nonempty) {U : Streams}
    (e : SigmaSublocale.openSub U ⊓ models S = ⊥) : U = ⊥ := by
  obtain ⟨p, hp⟩ := h
  have d : IsDense (models S) := IsDense.mono
    (le_iSup (fun q : S => randomFor q.val) ⟨p, hp⟩) (ran_coin_dense _ (toss_support p))
  have a : (SigmaSublocale.openSub U ⊓ models S).rel ⊥ ⊤ := by rw [e]; trivial
  rw [SigmaSublocale.openSub_inf_rel, bot_inf_eq, top_inf_eq] at a
  exact d U a

/-- The alarm is fixed before seeing any data or choosing any wrong model. -/
theorem exists_alarm (r : InteriorBias) {δ : ℝ} (hd : 0 < δ) :
    ∃ U, price r U < δ ∧ ∀ p : InteriorBias, p ≠ r → price p U = 1 := by
  obtain ⟨U, cheap, off⟩ :=
    (null_iff_off opens_isFitted (decreasing r)).mp (mistakes_null r) δ hd
  refine ⟨U, cheap, fun p hp => ?_⟩
  have h := (Random.ran_le_openSub_iff (law (toss p)) opens_isFitted U).mp
    ((wrong_le_exception hp).trans off.contains)
  rw [price, h, IsProbabilityValuation.measure_top, ENNReal.toReal_one]

theorem all_opens_iff {α : Type*} {l : Filter α} (q : α → InteriorBias) (r : InteriorBias) :
    (∀ U, Tendsto (fun i => price (q i) U) l (𝓝 (price r U))) ↔ ∀ᶠ i in l, q i = r := by
  constructor
  · intro h
    obtain ⟨U, cheap, high⟩ := exists_alarm r zero_lt_one
    filter_upwards [(h U).eventually (gt_mem_nhds cheap)] with i hi
    exact by_contra fun ne => (high _ ne).not_lt hi
  · intro h U
    exact tendsto_const_nhds.congr' (h.mono fun i hi => by simp [hi])

/-- Probability is additive on disjoint answers. -/
theorem price_sup (p : InteriorBias) {U V : Streams} (d : Disjoint U V) :
    price p (U ⊔ V) = price p U + price p V := by
  unfold price
  rw [map_sup_of_Disjoint _ d, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]

private theorem continuous_bit (b : Bool) :
    Continuous (fun p : InteriorBias => (toss p {b}).toReal) := by
  cases b
  · have h (p : InteriorBias) : (toss p {false}).toReal = 1 - p.val :=
      ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem
        ⟨p, p.property.1.le, p.property.2.le⟩ (measurableSet_singleton false) (by simp) rfl
    simp_rw [h]
    exact continuous_const.sub continuous_subtype_val
  · change Continuous (fun p : InteriorBias => bias (toss p))
    simp only [toss_bias]
    exact continuous_subtype_val

theorem continuous_prefix {n : ℕ} (w : Fin n → Bool) :
    Continuous (fun p => price p (prefixCylinder w).elt) := by
  simp only [price, prefixCylinder, RareBlocks.cylinder_mass, ENNReal.toReal_prod]
  exact continuous_finsetProd _ fun i _ => continuous_bit _

private theorem continuous_union {n : ℕ} (s : Finset (Fin n → Bool)) :
    Continuous (fun p => price p (s.sup fun w => (prefixCylinder w).elt)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sup_empty, price, SigmaValuation.map_bot]; exact continuous_const
  | @insert w s hw ih =>
    have d : Disjoint (prefixCylinder w).elt (s.sup fun v => (prefixCylinder v).elt) := by
      apply Finset.disjoint_sup_right.mpr
      intro v hv
      exact disjoint_iff.mpr (congrArg LocaleLean.Integration.Clopen.elt
        (disjoint_iff.mp (prefix_disjoint (show w ≠ v from fun e => hw (e.symm ▸ hv)))))
    simp only [Finset.sup_insert, price_sup _ d]
    exact (continuous_prefix w).add ih

/-- The part of U already certified by the first n observations. -/
def certified (U : Streams) (n : ℕ) : Streams := by
  classical
  exact (Finset.univ.filter fun w : Fin n → Bool => (prefixCylinder w).elt ≤ U).sup
    fun w => (prefixCylinder w).elt

theorem certified_le (U : Streams) (n : ℕ) : certified U n ≤ U := by
  classical
  exact Finset.sup_le fun _ hw => (Finset.mem_filter.mp hw).2

theorem le_certified {U : Streams} {n : ℕ} {w : Fin n → Bool}
    (h : (prefixCylinder w).elt ≤ U) : (prefixCylinder w).elt ≤ certified U n := by
  classical
  exact Finset.le_sup (f := fun w : Fin n → Bool => (prefixCylinder w).elt)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h⟩)

theorem continuous_certified (U : Streams) (n : ℕ) :
    Continuous (fun p => price p (certified U n)) := continuous_union _

theorem certified_mono (U : Streams) : Monotone (certified U) := by
  classical
  intro n m h
  apply Finset.sup_le
  intro w hw x hx
  let v : Fin m → Bool := fun i => x i
  have sub : (prefixCylinder v).elt ≤ (prefixCylinder w).elt := by
    intro y hy
    exact (mem_prefix w y).mpr fun i =>
      ((mem_prefix v y).mp hy ⟨i, i.isLt.trans_le h⟩).trans ((mem_prefix w x).mp hx i)
  exact le_certified (sub.trans (Finset.mem_filter.mp hw).2) ((mem_prefix v x).mpr fun _ => rfl)

theorem certified_cover (U : Streams) : σSup (certified U) = U := by
  refine le_antisymm (σSup_le _ _ (certified_le U)) ?_
  obtain ⟨C, eq, cases⟩ := prefix_cover U
  refine eq.ge.trans (σSup_le _ _ fun i => ?_)
  have sub := (le_σSup (fun j => (C j).elt) i).trans eq.le
  rcases cases i with e | ⟨n, w, e⟩
  · rw [e]
    exact bot_le (α := Streams)
  · rw [e] at sub ⊢
    exact (le_certified sub).trans (le_σSup (certified U) n)

theorem price_mono (p : InteriorBias) {U V : Streams} (h : U ≤ V) :
    price p U ≤ price p V :=
  ENNReal.toReal_mono (measure_ne_top _ _) ((law (toss p)).mono h)

theorem exists_certified (r : InteriorBias) (U : Streams) {t : ℝ} (h : t < price r U) :
    ∃ n, t < price r (certified U n) := by
  by_cases ht : t < 0
  · exact ⟨0, ht.trans_le ENNReal.toReal_nonneg⟩
  have a := (ENNReal.ofReal_lt_iff_lt_toReal (le_of_not_gt ht)
    ((law (toss r)).measure_ne_top U)).mpr h
  rw [← certified_cover U, σcontinuous _ (certified_mono U), lt_iSup_iff] at a
  obtain ⟨n, hn⟩ := a
  exact ⟨n, (ENNReal.ofReal_lt_iff_lt_toReal (le_of_not_gt ht) (measure_ne_top _ _)).mp hn⟩

/-- Every true strict lower bound can eventually be quoted. -/
theorem lower (r : InteriorBias) (U : Streams) {t : ℝ} (h : t < price r U) :
    ∀ᶠ p in 𝓝 r, t < price p U := by
  obtain ⟨n, h'⟩ := exists_certified r U h
  have c : Continuous (fun p => price p (certified U n)) := continuous_union _
  filter_upwards [c.continuousAt.eventually (lt_mem_nhds h')] with p hp
  exact lt_of_lt_of_le hp (price_mono p (certified_le U n))

/-- Either verdict has a finite witness, and a verdict arrives almost surely at r. -/
def Settles (r : InteriorBias) (U V : Streams) : Prop :=
  Disjoint U V ∧ randomFor r ≤ SigmaSublocale.openSub (U ⊔ V)

theorem Settles.total {r : InteriorBias} {U V : Streams} (h : Settles r U V) :
    price r U + price r V = 1 := by
  have eq := (Random.ran_le_openSub_iff (law (toss r)) opens_isFitted _).mp h.2
  rw [← price_sup _ h.1, price, eq, IsProbabilityValuation.measure_top, ENNReal.toReal_one]

theorem Settles.continuousAt {r : InteriorBias} {U V : Streams} (h : Settles r U V) :
    ContinuousAt (fun p => price p U) r := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [lower r U (sub_lt_self _ he), lower r V (sub_lt_self _ he)] with p a b
  have le := price_le_one p (U ⊔ V)
  rw [price_sup _ h.1] at le
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [h.total]

/-- All binary decisions made by a given finite horizon, simultaneously. -/
theorem uniform_finite (r : InteriorBias) (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ p in 𝓝 r, ∀ U, |price p (certified U n) - price r (certified U n)| < ε := by
  classical
  let C (s : Finset (Fin n → Bool)) := s.sup fun w => (prefixCylinder w).elt
  have a : ∀ᶠ p in 𝓝 r, ∀ s, |price p (C s) - price r (C s)| < ε := by
    apply eventually_all.mpr
    intro s
    simpa only [Real.dist_eq] using
      Metric.tendsto_nhds.mp ((continuous_union s).continuousAt (x := r)) ε he
  exact a.mono fun _ hp U => hp (Finset.univ.filter fun w : Fin n → Bool =>
    (prefixCylinder w).elt ≤ U)

/-- A common high-probability deadline under the truth suffices for uniform
accuracy. Decisions may be chosen after seeing the training history. -/
theorem uniform_settlement (r : InteriorBias) {ε : ℝ} (he : 0 < ε) (n : ℕ) :
    ∀ᶠ p in 𝓝 r, ∀ U V : Streams, Disjoint U V →
      1 - ε / 2 < price r (certified U n) + price r (certified V n) →
      |price p U - price r U| < ε := by
  filter_upwards [uniform_finite r n (half_pos he)] with p hp
  intro U V d good
  have total (q) : price q U + price q V ≤ 1 := by
    rw [← price_sup _ d]
    exact price_le_one q _
  have a (q W) := price_mono q (certified_le W n)
  exact abs_lt.mpr (by
    constructor <;> linarith [(abs_lt.mp (hp U)).1, (abs_lt.mp (hp V)).1,
      total p, total r, a p U, a p V, a r U, a r V])

/-- Any two distinct forecasts can be distinguished nearly perfectly even
by finite tests if the horizon may depend on the forecast. -/
theorem finite_separation {r p : InteriorBias} (ne : p ≠ r) {δ : ℝ} (hd : 0 < δ) :
    ∃ U n, price r (certified U n) < δ ∧ 1 - δ < price p (certified U n) := by
  obtain ⟨U, cheap, high⟩ := exists_alarm r hd
  obtain ⟨n, hn⟩ := exists_certified p U ((sub_lt_self 1 hd).trans_eq (high p ne).symm)
  exact ⟨U, n, (price_mono _ (certified_le _ _)).trans_lt cheap, hn⟩

end
end CantorSpace.Learning
