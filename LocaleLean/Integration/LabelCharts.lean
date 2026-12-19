/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.RareDecision

/-! # Encoding a whole observer by a cheap integer

Each cell of an integer generating an observer must be a clopen
chart, a region on which all new reports have old traces. Large
clopen charts are exactly the condition for generators of arbitrarily
small mean. Over a clopen-generated base every integer observer has
such charts, regardless of the distribution of its original label.
-/

open scoped ENNReal symmDiff
namespace LocaleLean.Integration.EventTask
open SigmaCompleteLattice SigmaValuation Conditioning TailLaw ReportFamily Search
open SigmaSublocale (IsFitted)
noncomputable section
universe u
variable {X B : Type u} [SigmaFrame X] [SigmaFrame B]
  {b : X →σ B} {S : Set B}
  {ν : SigmaValuation B} [IsFiniteValuation ν]

theorem known_seen (s : ReportFamily b S) {C : ℕ → Clopen B}
    (ok : ∀ n, Known S (C n)) (n : ℕ) : Known S (seen C n) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · change (⊥ : B) ∈ S
      simpa only [b.map_bot] using s.old ⊥
    change (⊤ : B) ∈ S
    simpa only [b.map_top] using s.old ⊤
  | succ i ih => exact (ok i).sup s ih

theorem known_first (s : ReportFamily b S) {C : ℕ → Clopen B}
    (ok : ∀ n, Known S (C n)) (n : ℕ) : first C n ∈ S :=
  s.inf (ok n).1 (known_seen s ok n).2

def labelBit (a : Set ℕ →σ B) (s : Set ℕ) : Clopen B :=
  ⟨a s, a sᶜ, IsCompl.of_eq
    (by rw [← a.map_inf, inf_compl_eq_bot, a.map_bot])
    (by rw [← a.map_sup, sup_compl_eq_top, a.map_top])⟩

theorem known_label (b : X →σ B) (a : Set ℕ →σ B) (s : Set ℕ) :
    Known (labelReports b a) (labelBit a s) :=
  ⟨subset_generated _ _ (Set.mem_range_self _), subset_generated _ _ (Set.mem_range_self _)⟩

theorem label_charts (b : X →σ B) (a : Set ℕ →σ B) (i : ℕ) :
    cells a i ∈ charts b (labelReports b a) := fun _ f => label_trace b a i f _ rfl

theorem generates_iff (s : ReportFamily b S) (a : Set ℕ →σ B) :
    labelReports b a = S ↔ ∀ i, cells a i ∈ S ∧ cells a i ∈ charts b S := by
  refine ⟨fun eq => ?_, fun ok => ?_⟩
  · rw [← eq]
    exact fun i => ⟨label_mem b a i, label_charts b a i⟩
  refine le_antisymm (label_le b a s fun i => (ok i).1) ?_
  exact ((polarity b).mp (Set.Subset.rfl (s := charts b S))).trans (forced
    (generated_family _ _) ⟨cells a, label_cover a, fun i => ⟨label_mem b a i, (ok i).2⟩⟩)

theorem first_generates (s : ReportFamily b S) {C : ℕ → Clopen B}
    (ok : ∀ i, Known S (C i) ∧ (C i).elt ∈ charts b S)
    (cov : σSup (fun i => (C i).elt) = ⊤) : labelReports b (firstAnswer C cov) = S := by
  apply (generates_iff s _).mpr
  intro i
  rw [cells, firstAnswer_eq]
  exact ⟨known_first s (fun j => (ok j).1) i, charts_lower b inf_le_left (ok i).2⟩

theorem label_generated_iff (s : ReportFamily b S) :
    (∃ a, labelReports b a = S) ↔
    ∃ C : ℕ → Clopen B, σSup (fun i => (C i).elt) = ⊤ ∧
      ∀ i, Known S (C i) ∧ (C i).elt ∈ charts b S := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨fun i => labelBit a {i}, label_cover a, fun i =>
      ⟨known_label _ _ _, label_charts _ _ _⟩⟩
  rintro ⟨C, cov, ok⟩
  exact ⟨_, first_generates s ok cov⟩

def LargeCharts (ν : SigmaValuation B) (b : X →σ B) (S : Set B) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : Clopen B, Known S C ∧ C.elt ∈ charts b S ∧ (ν C.compl).toReal < ε

/-- The first successful test among any rapidly improving guesses
has low mean. Their success regions need not increase. -/
theorem fast_search (faith : Random.IsFaithful ν) {P : Clopen B → Prop}
    (large : ∀ r : ℝ, 0 < r → ∃ D, P D ∧ (ν D.compl).toReal < r)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ (C : ℕ → Clopen B) (cov : σSup (fun i => (C i).elt) = ⊤),
      (∀ i, P (C i)) ∧ mean ν (firstAnswer C cov) < ENNReal.ofReal ε := by
  let w (i : ℕ) := ENNReal.ofReal (ε/2) * (2⁻¹ : ℝ≥0∞) ^ (i+1)
  have hw (i : ℕ) : 0 < (w i).toReal := by
    unfold w
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_pow,
      ENNReal.toReal_inv]
    simp only [ENNReal.toReal_ofNat]
    positivity
  choose C ok small using fun i : ℕ => large (min (w i).toReal (1 / (i+1 : ℝ)))
    (lt_min (hw i) (by positivity))
  obtain ⟨V, cov, c⟩ := cover_complements (μ := ν) faith SigmaFrameHom.id (fun _ => rfl)
    (U := fun i => (C i).compl) (fun i => (lt_min_iff.mp (small i)).2)
    (fun i => ⟨_, (C i).isCompl'.symm⟩)
  have full : σSup (fun i => (C i).elt) = ⊤ :=
    (congrArg σSup (funext fun i => (C i).isCompl'.symm.right_unique (c i))).trans cov
  refine ⟨C, full, ok, ?_⟩
  have tail (i : ℕ) : ν (firstAnswer C full (Set.Ioi i)) ≤ w i := by
    have pair := cell_tail (firstAnswer C full) i
    rw [first_prefix C full] at pair
    have sub := (C i).isCompl'.Antitone pair (le_partialSup (fun j => (C j).elt)
      (Nat.lt_succ_self i))
    refine (ν.mono sub).trans (le_trans ?_ ENNReal.ofReal_toReal_le)
    exact ((ENNReal.lt_ofReal_iff_toReal_lt (ν.measure_ne_top _)).mpr
      (lt_min_iff.mp (small i)).1).le
  have total : (∑' i, w i) = ENNReal.ofReal (ε / 2) := by
    unfold w
    simp_rw [pow_succ]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two,
      ENNReal.mul_inv_cancel, mul_one] <;> norm_num
  rw [mean_eq_sum_tails]
  exact (tsum_le_tsum tail).trans_lt
    (total.trans_lt ((ENNReal.ofReal_lt_ofReal_iff pos).mpr (half_lt_self pos)))

theorem cheap_generator_iff (faith : Random.IsFaithful ν) (s : ReportFamily b S) :
    (∀ ε : ℝ, 0 < ε → ∃ a, labelReports b a = S ∧ mean ν a < ENNReal.ofReal ε) ↔
      LargeCharts ν b S := by
  constructor
  · intro h ε pos
    obtain ⟨a, rfl, cheap⟩ := h ε pos
    refine ⟨labelBit a {0}, known_label _ _ _, label_charts _ _ _, ?_⟩
    change (ν (a ({0}ᶜ))).toReal < ε
    have e : ({0}ᶜ : Set ℕ) = Set.Ioi 0 := by
      ext i
      exact Nat.pos_iff_ne_zero.symm
    rw [e]
    rw [mean_eq_sum_tails] at cheap
    exact ENNReal.toReal_lt_of_lt_ofReal ((le_tsum (fun i => ν (a (Set.Ioi i))) 0).trans_lt cheap)
  intro h ε pos
  obtain ⟨C, cov, ok, cost⟩ := fast_search faith
    (P := fun D => Known S D ∧ D.elt ∈ charts b S) (by
      intro r hr
      obtain ⟨D, k, old, small⟩ := h r hr
      exact ⟨D, ⟨k, old⟩, small⟩) pos
  exact ⟨_, first_generates s ok cov, cost⟩

/-- A finite list of predicted cells suffices on the part where
the true label belongs to the list and every prediction is correct.
Both tests are decidable with the original integer and old clopens. -/
theorem large_label_charts (cover : CoversOutside b ν) (base : ClopenGenerated X)
    (a : Set ℕ →σ B) : LargeCharts ν b (labelReports b a) := by
  let C := fun i : ℕ => labelBit a {i}
  intro ε pos
  obtain ⟨n, small⟩ := small_remainder ν (cells a) (half_pos pos)
  let prefixBit := labelBit a (Set.Iio n)
  have prefixEq : partialSup (cells a) n = prefixBit.elt := cell_prefix a n
  have tail : (ν prefixBit.compl).toReal < ε / 2 := by
    apply small
    · rw [prefixEq]
      exact prefixBit.isCompl'.disjoint
    rw [show σSup (cells a) = ⊤ from label_cover a]
    exact le_top
  let err (i : ℕ) (Y : Clopen X) := C i ∆ liftBit b Y
  obtain ⟨U, tiny, ok⟩ := ObservationFiltration.small_union (μ := ν) (half_pos pos)
    (fun i W => ∃ Y, (err i Y).elt = W) (fun i r hr => by
      obtain ⟨Y, cost⟩ := predict_bit cover base (C i) hr
      exact ⟨_, cost, Y, rfl⟩)
  choose V le Y eq using ok
  let mistakes := fun i => err i (Y i)
  have bound : (seen mistakes n).elt ≤ U := by
    rw [seen_eq]
    exact Finset.sup_le fun i _ => (eq i).le.trans (le i)
  let D := prefixBit ⊓ (seen mistakes n)ᶜ
  have fam := (label_decisions b a).1
  have known (i) : Known (labelReports b a) (mistakes i) :=
    (known_label b a {i}).error fam (Known.old fam (Y i))
  refine ⟨D, (known_label b a _).inf fam (known_seen fam known n).neg, ?_, ?_⟩
  · suffices sub : labelReports b a ⊆ traces b {D.elt} from
      fun _ h => sub h D.elt rfl
    apply label_le b a (trace_family _ _)
    rintro i _ (rfl : _ = D.elt)
    by_cases hi : i < n
    · have inside : D.elt ≤ (mistakes i).compl := by
        apply le_trans inf_le_right
        apply (mistakes i).isCompl'.Antitone (seen mistakes n).isCompl'
        rw [seen_eq]
        exact le_partialSup (fun j => (mistakes j).elt) hi
      refine ⟨(Y i).elt, ?_⟩
      have same : a {i} ⊓ (mistakes i).compl = b (Y i).elt ⊓ (mistakes i).compl :=
        predicts (C i) (liftBit b (Y i))
      rw [← inf_eq_right.mpr inside, ← inf_assoc, same, inf_assoc]
    have z : ({i} : Set ℕ) ⊓ Set.Iio n = ⊥ :=
      disjoint_iff.mp (Set.disjoint_singleton_left.mpr hi)
    refine ⟨⊥, ?_⟩
    change a {i} ⊓ (a (Set.Iio n) ⊓ (seen mistakes n).compl) = _
    rw [← inf_assoc, ← a.map_inf, z, a.map_bot, bot_inf_eq, b.map_bot, bot_inf_eq]
  change (ν (prefixBit.compl ⊔ (seen mistakes n).elt)).toReal < ε
  exact small_sum tail ((ENNReal.toReal_mono (ν.measure_ne_top _) (ν.mono bound)).trans_lt tiny)

variable {μ : SigmaValuation X} [IsFiniteValuation μ] {fit : IsFitted X}
local notation "H" => Hull μ fit
local notation "J" => embed μ fit

/-- Exact same report family, arbitrarily small expected new integer.
Decoding uses the old reports as side information. -/
theorem recode (base : ClopenGenerated X) (a : Set ℕ →σ H) {ε : ℝ} (pos : 0 < ε) :
    ∃ t, labelReports J t = labelReports J a ∧ mean (mass μ fit) t < ENNReal.ofReal ε :=
  (cheap_generator_iff (faithful μ fit) (label_decisions J a).1).mpr
    (large_label_charts (hull_covers fit) base a) ε pos

theorem cheap_relative (base : ClopenGenerated X) {P : LowerSet H}
    (ok : Solves (P : Set H) Set.univ) {ε : ℝ} (pos : 0 < ε) :
    ∃ t, Solves P (labelReports J t) ∧ mean (mass μ fit) t < ENNReal.ofReal ε := by
  obtain ⟨W, cov, good⟩ := ok
  obtain ⟨S, byLabel, _, _⟩ := isolate_label J (hull_boolean fit) P.lower
    ⟨W, cov, good⟩ (good 0).2
  have sol := byLabel.solves
  obtain ⟨a, rfl, _⟩ := byLabel
  obtain ⟨t, eq, cost⟩ := recode base a pos
  exact ⟨t, eq.symm ▸ sol, cost⟩

/-- Cheap integer observations still test the entire ordering of
requests, including when no cheap label by itself answers the task. -/
theorem request_cheap_iff (base : ClopenGenerated X) {P : LowerSet H}
    (ok : Solves (P : Set H) Set.univ) {ε : ℝ} (pos : 0 < ε) (n : Nucleus (LowerSet H)) :
    n ≤ request fit P ↔ ∀ t : Set ℕ →σ H, Solves P (labelReports J t) →
      mean (mass μ fit) t < ENNReal.ofReal ε → n ≤ logic (labelObserver fit t) := by
  refine ⟨fun le t sol _ => le.trans ((request_le_iff _ _).mpr sol), fun h => ?_⟩
  apply (request_labels_iff ok n).mpr
  rintro S ⟨a, e, good⟩
  obtain ⟨t, eq, cost⟩ := recode base a pos
  have same : S = labelObserver fit t := Subtype.ext (e.trans eq.symm)
  rw [same]
  apply h _ _ cost
  rw [eq]
  exact ByLabel.solves ⟨a, rfl, good⟩


end
end LocaleLean.Integration.EventTask
