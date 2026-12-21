/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.CoinBlocks
import LocaleLean.Integration.CommonSupport
import LocaleLean.Integration.SingularCoins

/-! # A closed restriction separating one bias from all the others

Choose a sequence of disjoint blocks [n, 2n) using the strong law for r.
The open test succeeds when any of their means is sufficiently close to r.
It costs one under r. Under each other interior bias the tail of the test
costs less than one, even conditional on any prescribed earlier prefix.
-/

open MeasureTheory Filter TopologicalSpace SigmaCompleteLattice SigmaValuation
open scoped ENNReal Topology unitInterval
namespace CantorSpace.Frequency
open LocaleLean.Integration.TailLaw Random.CommonSupport
noncomputable section

/-- Probabilities on the open unit interval. -/
abbrev InteriorBias := Set.Ioo (0 : ℝ) 1

def toss (p : InteriorBias) := coin ⟨p, p.property.1.le, p.property.2.le⟩

instance (p : InteriorBias) : IsProbabilityMeasure (toss p) := coin_probability _

@[simp] theorem toss_bias (p : InteriorBias) : bias (toss p) = p := coin_bias _

theorem toss_support (p : InteriorBias) : ∀ b, toss p {b} ≠ 0 :=
  coin_support _ p.property.1 p.property.2

namespace Separate

private def radius (r : InteriorBias) (i : ℕ) : ℝ := min r.val (1 / (i + 1 : ℝ))

private theorem radius_pos (r : InteriorBias) (i : ℕ) : 0 < radius r i :=
  lt_min r.property.1 (by positivity)

/-- At step i, the failure probability for r will be bounded by 1/(i + 1). -/
private theorem schedule (r : InteriorBias) :
    ∃ n : ℕ → ℕ, (∀ i, 0 < n i) ∧ (∀ i, n i + n i ≤ n (i + 1)) ∧
      ∀ i, law (toss r) (after (far r (radius r i / 4)) (n i)) <
        ENNReal.ofReal (1 / (i + 1 : ℝ)) := by
  have pick (i k : ℕ) : ∃ n : ℕ, k < n ∧
      law (toss r) (after (far r (radius r i / 4)) n) < ENNReal.ofReal (1 / (i + 1 : ℝ)) := by
    have t := tendsto_far (toss r) (div_pos (radius_pos r i) (by norm_num : (0:ℝ) < 4))
    rw [toss_bias] at t
    exact ((eventually_gt_atTop k).and
      (t.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity))))).exists
  choose f hf cost using pick
  let n : ℕ → ℕ := Nat.rec (f 0 0) fun i a => f (i + 1) (a+a)
  refine ⟨n, ?_, fun i => (hf (i + 1) (n i + n i)).le, ?_⟩
  · rintro (_ | i)
    · exact hf 0 0
    · exact Nat.zero_lt_of_lt (hf (i + 1) (n i + n i))
  · rintro (_ | i)
    · exact cost 0 0
    · exact cost (i + 1) (n i + n i)

private def hit (r : InteriorBias) (n : ℕ → ℕ) (i : ℕ) : Streams :=
  ⟨{x | |blockMean (n i) x - r| < radius r i},
    isOpen_lt (((continuous_frequency (n i)).comp
      (continuous_pi fun j => continuous_apply (n i + j))).sub continuous_const).abs
      continuous_const⟩

private theorem mem_hit {x : ℕ → Bool} {r : InteriorBias} {n : ℕ → ℕ} {i : ℕ} :
    x ∈ hit r n i ↔ |blockMean (n i) x - r| < radius r i := Iff.rfl

private theorem avoids (r : InteriorBias) (n : ℕ → ℕ) : after (hit r n) 0 ≠ ⊤ := by
  intro e
  have a : (fun _ => false) ∈ after (hit r n) 0 := by rw [e]; trivial
  obtain ⟨i, h⟩ := mem_after.mp a
  rw [mem_hit] at h
  have z : blockMean (n (i + 0)) (fun _ => false) = 0 := by simp [blockMean, frequency, bit]
  rw [z, zero_sub, abs_neg, abs_of_pos r.property.1] at h
  exact (min_le_left _ _).not_gt h

private theorem full (r : InteriorBias) (n : ℕ → ℕ)
    (cost : ∀ i, law (toss r) (after (far r (radius r i / 4)) (n i)) <
        ENNReal.ofReal (1 / (i + 1 : ℝ))) :
    law (toss r) (after (hit r n) 0) = 1 := by
  let U := after (hit r n) 0
  let μ := law (toss r)
  suffices μ ⊤ ≤ μ U by
    rw [← IsProbabilityValuation.measure_top (μ := μ)]
    exact le_antisymm (μ.le_map_top _) this
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds
    (show Tendsto (fun i : ℕ => μ U + ENNReal.ofReal (1 / (i + 1 : ℝ))) atTop (𝓝 (μ U)) by
      simpa using (ENNReal.tendsto_ofReal
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).const_add (μ U))
  intro i
  let D := after (far r (radius r i / 4)) (n i)
  have cov : (⊤ : Streams) ≤ U ⊔ D := by
    intro x _
    by_cases h : x ∈ D
    · exact Or.inr h
    have good (j : ℕ) : |frequency (j + n i) x - r| ≤ radius r i / 4 :=
      le_of_not_gt fun e => h (mem_after.mpr ⟨j, e⟩)
    refine Or.inl (mem_after.mpr ⟨i, mem_hit.mpr ?_⟩)
    rw [Nat.add_zero, blockMean_eq]
    have a := abs_le.mp (good 0)
    rw [zero_add] at a
    have b := abs_le.mp (good (n i))
    have := radius_pos r i
    exact abs_lt.mpr (by constructor <;> linarith)
  exact (μ.mono cov).trans ((μ.map_sup _ _).trans (add_le_add le_rfl (cost i).le))

/-- With any other bias, the chance of a hit somewhere in the tail goes to zero. -/
private theorem tail (r p : InteriorBias) (diff : p ≠ r) (n : ℕ → ℕ) (grow : ∀ i, i ≤ n i) :
    ∀ᶠ k in atTop, law (toss p) (after (hit r n) k) < 1 := by
  let δ := |p.val - r.val| / 5
  have sep := abs_pos.mpr (sub_ne_zero.mpr (show p.val ≠ r.val from fun e => diff (Subtype.ext e)))
  have pos : 0 < δ := by unfold δ; positivity
  have t := tendsto_far (toss p) pos
  rw [toss_bias] at t
  have small := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds pos)
  filter_upwards [t.eventually (gt_mem_nhds zero_lt_one), small] with k cost hk
  apply lt_of_le_of_lt ((law (toss p)).mono ?_) cost
  intro x hx
  obtain ⟨j, hj⟩ := mem_after.mp hx
  rw [mem_hit, blockMean_eq] at hj
  by_contra bad
  have good (l : ℕ) (hl : k ≤ l) : |frequency l x - p| ≤ δ := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [add_comm]
    exact le_of_not_gt fun e => bad (mem_after.mpr ⟨i, e⟩)
  have a := abs_le.mp (good _ ((Nat.le_add_left k j).trans (grow _)))
  have b := abs_le.mp (good (n (j + k) + n (j + k)) (by have := grow (j + k); omega))
  have c := abs_lt.mp (hj.trans_le (min_le_right _ _))
  have d : 1 / ((j + k : ℕ) + 1 : ℝ) ≤ 1 / ((k : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (Nat.cast_le.mpr (Nat.le_add_left _ _)) _)
  change 1 / ((k : ℝ) + 1) < δ at hk
  have e : |p.val - r.val| < 5 * δ := abs_lt.mpr (by constructor <;> linarith)
  unfold δ at e
  linarith

private theorem hit_congr (r : InteriorBias) (n : ℕ → ℕ) (i : ℕ) (x y : ℕ → Bool)
    (h : ∀ j, n i ≤ j → j < n i + n i → x j = y j) :
    x ∈ hit r n i ↔ y ∈ hit r n i := by
  rw [mem_hit, mem_hit, blockMean_congr h]

private theorem support (r p : InteriorBias) (diff : p ≠ r) (n : ℕ → ℕ)
    (pos : ∀ i, 0 < n i) (step : ∀ i, n i + n i ≤ n (i + 1)) :
    FullOn (law (toss p)) (after (hit r n) 0) := by
  have mono : StrictMono n := strictMono_nat_of_lt_succ fun i =>
    (Nat.lt_add_of_pos_right (pos i)).trans_le (step i)
  let μ := law (toss p)
  let U := after (hit r n) 0
  intro W he
  by_contra bad
  obtain ⟨x, hx, miss⟩ := Set.not_subset.mp bad
  obtain ⟨s, u, hs, sub⟩ := isOpen_pi_iff.mp W.isOpen _ hx
  obtain ⟨k, cheap, large⟩ := ((tail r p diff n mono.id_le).and
    (eventually_gt_atTop (s.sup id))).exists
  let C := (cylinder (Finset.range (n k)) x).elt
  let D := after (hit r n) k
  have cw : C ≤ W := by
    intro y hy
    apply sub
    intro i hi
    have h : i < n k :=
      lt_of_le_of_lt (Finset.le_sup (f := id) hi) (large.trans_le (mono.id_le _))
    rw [(mem_cylinder _ _ _).mp hy i (Finset.mem_range.mpr h)]
    exact (hs i hi).2
  have ne : μ C ≠ 0 := by
    intro z
    have eq := full_support _ (toss_support p) C z
    have hx' : x ∈ C := (mem_cylinder _ _ _).mpr fun _ _ => rfl
    rw [eq] at hx'
    exact hx'
  have incl : C ⊓ U ≤ C ⊓ D := by
    rintro y ⟨hy, a⟩
    obtain ⟨i, hi⟩ := mem_after.mp a
    rw [Nat.add_zero] at hi
    refine ⟨hy, mem_after.mpr ?_⟩
    by_cases ik : k ≤ i
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ik
      exact ⟨j, by rwa [add_comm]⟩
    have ends := (step i).trans (mono.monotone (Nat.lt_of_not_ge ik))
    apply False.elim
    apply miss
    exact mem_after.mpr ⟨i, (hit_congr r n i y x (fun j _ hj =>
      (mem_cylinder _ _ _).mp hy j (Finset.mem_range.mpr (hj.trans_le ends)))).mp hi⟩
  have ind : μ (C ⊓ D) = μ C * μ D := by
    apply prefix_tail (toss p) (n k) C.isOpen.measurableSet D.isOpen.measurableSet
    · intro y z h
      change y ∈ C ↔ z ∈ C
      rw [mem_cylinder, mem_cylinder]
      exact forall_congr' fun j => forall_congr' fun hj => by rw [h j (Finset.mem_range.mp hj)]
    · intro y z h
      change y ∈ D ↔ z ∈ D
      rw [mem_after, mem_after]
      exact exists_congr fun j => hit_congr _ _ _ _ _ fun l hl _ =>
        h l ((mono.monotone (Nat.le_add_left _ _)).trans hl)
  have eq : μ C = μ (C ⊓ U) := by
    have rel := (Random.ran_rel_iff μ opens_isFitted W (W ⊓ U)).mpr
      (by rw [← inf_assoc, inf_idem]; exact ⟨he, rfl⟩)
    have rel' := (Random.ran μ).inf_congr ((Random.ran μ).refl C) rel
    rw [← inf_assoc, inf_eq_left.mpr cw] at rel'
    simpa [← inf_assoc] using ((Random.ran_rel_iff μ opens_isFitted _ _).mp rel').1
  have lt : μ (C ⊓ D) < μ C := by
    rw [ind]
    exact ((ENNReal.mul_lt_mul_iff_right ne (μ.measure_ne_top C)).mpr cheap).trans_eq (mul_one _)
  exact lt.not_ge (eq.le.trans (μ.mono incl))

/-- One proper open of full r-mass whose closed complement has full
relative support simultaneously under every other interior bias. -/
theorem exists_test (r : InteriorBias) :
    ∃ U : Streams, U ≠ ⊤ ∧ law (toss r) U = 1 ∧
      ∀ p : InteriorBias, p ≠ r → FullOn (law (toss p)) U := by
  obtain ⟨n, pos, step, cost⟩ := schedule r
  exact ⟨_, avoids r n, full r n cost, fun p diff => support r p diff n pos step⟩

end Separate

open SigmaSublocale (openSub closedSub)

/-- Randomness for one interior bias. -/
def randomFor (p : InteriorBias) := Random.ran (law (toss p))

/-- Impose all the listed priors on the same coin stream. -/
def simultaneous (S : Set InteriorBias) : SigmaSublocale Streams :=
  ⨅ p : S, randomFor p.val

/-- A single nonempty witness common to all other biases that misses r entirely. -/
theorem separating_piece (r : InteriorBias) :
    ∃ Z : SigmaSublocale Streams, Z ≠ ⊥ ∧ Z ⊓ randomFor r = ⊥ ∧
      ∀ p : InteriorBias, p ≠ r → Z ≤ randomFor p := by
  obtain ⟨U, proper, full, support⟩ := Separate.exists_test r
  let Z := clearCongr (SigmaIdeal.principal U)
  have sub : Z ≤ closedSub U := (clearCongr_le_generalizedClosed _).trans
    (generalizedClosed_principal U).le
  have le : randomFor r ≤ openSub U := (Random.ran_le_openSub_iff _ opens_isFitted _).mpr
    (full.trans IsProbabilityValuation.measure_top.symm)
  refine ⟨Z, ?_, bot_unique ((inf_le_inf sub le).trans
    ((inf_comm _ _).trans (SigmaSublocale.openSub_inf_closedSub_eq_bot _)).le),
    fun p hp => (support_iff opens_isFitted _ _).mpr (support p hp)⟩
  intro e
  have h : Z.rel ⊥ ⊤ := by rw [e]; trivial
  exact proper (top_unique ((clearCongr_rel_bot _ _).mp h))

/-- No interior Bernoulli law is entailed by any collection of other laws
from this family, even when their biases approach the omitted bias. -/
theorem entails_iff (S : Set InteriorBias) (r : InteriorBias) :
    simultaneous S ≤ randomFor r ↔ r ∈ S := by
  refine ⟨fun h => ?_, fun hr => iInf_le (fun p : S => randomFor p.val) ⟨r, hr⟩⟩
  by_contra hr
  obtain ⟨Z, ne, miss, all⟩ := separating_piece r
  have le : Z ≤ simultaneous S := le_iInf fun p => all p.val (fun e => hr (e ▸ p.property))
  exact ne (bot_unique ((le_inf le_rfl (le.trans h)).trans miss.le))

/-- An order embedding of the reverse powerset of the open unit interval. -/
theorem simultaneous_le_iff (S T : Set InteriorBias) :
    simultaneous S ≤ simultaneous T ↔ T ⊆ S := by
  constructor
  · exact fun h r hr => (entails_iff S r).mp (h.trans ((entails_iff T r).mpr hr))
  · exact fun h => le_iInf fun p => (entails_iff S p.val).mpr (h p.property)

def simultaneousEmbedding : (Set InteriorBias)ᵒᵈ ↪o SigmaSublocale Streams where
  toFun S := simultaneous S.ofDual
  inj' := fun _ _ e => OrderDual.ofDual.injective
    (Set.Subset.antisymm ((simultaneous_le_iff _ _).mp e.ge)
      ((simultaneous_le_iff _ _).mp e.le))
  map_rel_iff' := simultaneous_le_iff _ _

/-- On the entire common sublocale, the running frequency visits each
intermediate value to every positive accuracy arbitrarily late. -/
theorem between {p r q : InteriorBias} (pr : p < r) (rq : r < q)
    {ε : ℝ} (he : 0 < ε) :
    randomFor p ⊓ randomFor q ≤ infinitelyOften (near r ε) := by
  have lo := ran_near (toss p) (sub_pos.mpr (show p.val < r.val from pr))
  have hi := ran_near (toss q) (sub_pos.mpr (show r.val < q.val from rq))
  rw [toss_bias] at lo hi
  apply SigmaSublocale.le_iInf
  intro N
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt he
  let A := randomFor p ⊓ randomFor q
  have low : A ≤ openSub (after (near p (r.val - p.val)) (m + N)) :=
    inf_le_left.trans (lo.trans (SigmaSublocale.iInf_le _ _))
  change A ≤ _
  rw [← inf_eq_left.mpr low, after, SigmaSublocale.inf_openSub_σSup]
  apply SigmaSublocale.iSup_le
  intro j
  let i := j + (m + N)
  have high : A ≤ openSub (after (near q (q.val - r.val)) i) :=
    inf_le_right.trans (hi.trans (SigmaSublocale.iInf_le _ _))
  refine (inf_le_inf_right _ high).trans ?_
  rw [← SigmaSublocale.openSub_inf]
  apply SigmaSublocale.openSub_mono
  rintro x ⟨a, b⟩
  obtain ⟨l, hl⟩ := mem_after.mp a
  change |frequency (l + i) x - q| < q.val - r.val at hl
  change |frequency i x - p| < r.val - p.val at b
  have small : 1 / ((i : ℝ) + 1) < ε :=
    (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < m + 1)
      (add_le_add_left (Nat.cast_le.mpr (show m ≤ i by unfold i; omega)) 1)).trans_lt hm
  obtain ⟨k, ik, _, hk⟩ := crosses x (Nat.le_add_left i l) r.property.1.le small
    (by linarith [(abs_lt.mp b).2]) (by linarith [(abs_lt.mp hl).1])
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show N ≤ k by unfold i at ik; omega)
  exact mem_after.mpr ⟨d, by rw [add_comm, ← hd]; exact hk⟩

/-- The same nonempty piece revisits r but is disjoint from randomness for r. -/
theorem frequency_without_randomness {p r q : InteriorBias} (pr : p < r) (rq : r < q) :
    ∃ Z : SigmaSublocale Streams, Z ≠ ⊥ ∧ Z ≤ randomFor p ⊓ randomFor q ∧
      Z ⊓ randomFor r = ⊥ ∧ ∀ ε : ℝ, 0 < ε → Z ≤ infinitelyOften (near r ε) := by
  obtain ⟨Z, ne, miss, all⟩ := separating_piece r
  have le := le_inf (all p pr.ne) (all q rq.ne')
  exact ⟨Z, ne, le, miss, fun _ he => le.trans (between pr rq he)⟩

/-- One piece for each omitted bias. -/
def exceptBias (r : InteriorBias) := (separating_piece r).choose

theorem exceptBias_ne (r : InteriorBias) : exceptBias r ≠ ⊥ :=
  (separating_piece r).choose_spec.1

theorem exceptBias_misses (r : InteriorBias) : exceptBias r ⊓ randomFor r = ⊥ :=
  (separating_piece r).choose_spec.2.1

theorem exceptBias_le {r p : InteriorBias} (h : p ≠ r) : exceptBias r ≤ randomFor p :=
  (separating_piece r).choose_spec.2.2 p h

theorem exceptBias_disjoint : Pairwise (fun p q => Disjoint (exceptBias p) (exceptBias q)) :=
  fun p _ ne => disjoint_iff.mpr (bot_unique
    ((inf_le_inf_left _ (exceptBias_le ne)).trans (exceptBias_misses p).le))

private theorem sides (r : InteriorBias) : ∃ p q : InteriorBias, p < r ∧ r < q := by
  have lo := r.property.1
  have hi := r.property.2
  refine ⟨⟨r.val / 2, by constructor <;> linarith⟩,
    ⟨(r.val + 1) / 2, by constructor <;> linarith⟩, ?_, ?_⟩
  · change r.val / 2 < r.val
    linarith
  · change r.val < (r.val + 1) / 2
    linarith

/-- All the pieces have exactly the same positive answers to the entire family
of frequency recurrence questions, including at the bias each piece excludes. -/
theorem exceptBias_visits (r p : InteriorBias) {ε : ℝ} (he : 0 < ε) :
    exceptBias r ≤ infinitelyOften (near p ε) := by
  by_cases h : p = r
  · subst p
    obtain ⟨a, b, ha, hb⟩ := sides r
    exact (le_inf (exceptBias_le ha.ne) (exceptBias_le hb.ne')).trans (between ha hb he)
  have le := ran_near (toss p) he
  rw [toss_bias] at le
  exact (exceptBias_le h).trans le

/-- Every coin law assigns zero mass to every piece, including the two
degenerate laws. The logical exclusions vary with the piece. -/
theorem exceptBias_null (r : InteriorBias) (m : Measure Bool) [IsProbabilityMeasure m] :
    (law m).outerSub (exceptBias r) = 0 := by
  obtain ⟨a, b, ha, hb⟩ := sides r
  have null (p : InteriorBias) (ne : p ≠ r) (diff : bias m ≠ p.val) :
      (law m).outerSub (exceptBias r) = 0 :=
    le_zero_iff.mp (((law m).outerSub_mono (exceptBias_le ne)).trans
      (other_ran_null m (toss p) (by rwa [toss_bias])).le)
  by_cases e : bias m = a.val
  · exact null b hb.ne' (e ▸ (show a.val ≠ b.val from (show a.val < b.val from ha.trans hb).ne))
  · exact null a ha.ne e

theorem exceptBias_no_law (r : InteriorBias) :
    ¬ ∃ ν : SigmaValuation (exceptBias r).Quotient, IsProbabilityValuation ν := by
  obtain ⟨a, _, ha, _⟩ := sides r
  exact (Random.null_inside_ran_iff_no_probability (law (toss a)) opens_isFitted _
    (exceptBias_le ha.ne)).mp (exceptBias_null _ _)

end
end CantorSpace.Frequency
