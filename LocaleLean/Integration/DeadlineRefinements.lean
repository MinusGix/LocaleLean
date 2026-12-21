/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.Certification
import LocaleLean.Integration.DeadlineIndex
import LocaleLean.Integration.FiniteAnswers
import LocaleLean.Integration.LocalDeadlines
import LocaleLean.Integration.MeasuredFit

/-! # Which tests are forced by a common cover of deadlines?

On a countably based faithful finite fitted observer, suppose each row of
decreasing open violations separately has local deadlines. Even among
solutions obtained by deciding the tails of one cheap integer, the only
tests common to all solutions are the original reports.
-/

open scoped ENNReal LocaleIntegral
namespace LocaleLean.Integration.TailLaw
open SigmaCompleteLattice SigmaValuation Conditioning
open SigmaSublocale (IsFitted)
noncomputable section
universe u
variable {X : Type u} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]
  (fit : IsFitted X) (faith : Random.IsFaithful μ) {A : ℕ → ℕ → X}
  (anti : ∀ k, Antitone (A k)) (rows : ∀ k, Deadlines SigmaFrameHom.id (A k))

local notation "H" => Hull μ fit
local notation "J" => embed μ fit

include fit faith in
/-- Retain finitely many members of a cover and cover the remainder
by an old open of small mass. The two opens may overlap. -/
private theorem finite_part {W : ℕ → X} (cov : σSup W = ⊤) {r : ℝ} (hr : 0 < r) :
    ∃ U n, (μ U).toReal < r ∧ partialSup W n ⊔ U = ⊤ := by
  let e := ENNReal.ofReal (r / 2)
  have pos : 0 < e := ENNReal.ofReal_pos.mpr (half_pos hr)
  have near : μ ⊤ < (⨆ n, μ (partialSup W n)) + e := by
    rw [← μ.σcontinuous (partialSup_mono W), ← σSup_eq_σSup_partialSup, cov]
    exact ENNReal.lt_add_right (μ.measure_ne_top _) pos.ne'
  rw [ENNReal.iSup_add, lt_iSup_iff] at near
  obtain ⟨n, hn⟩ := near
  let V := partialSup W n
  obtain ⟨U, eq, lt⟩ := hull_cover fit (J V) pos
  have top : V ⊔ U = ⊤ := injective_of_faithful μ fit faith (by
    rw [SigmaFrameHom.map_sup, SigmaFrameHom.map_top, eq])
  rw [← map_inf, mass_embed] at lt
  refine ⟨U, n, ENNReal.toReal_lt_of_lt_ofReal ?_, top⟩
  apply (ENNReal.add_lt_add_iff_left (μ.measure_ne_top V)).mp
  rw [μ.modular, top, show ENNReal.ofReal r = e + e by
    rw [show e = ENNReal.ofReal (r / 2) from rfl, ← ENNReal.ofReal_add
      (half_pos hr).le (half_pos hr).le, add_halves], ← add_assoc]
  exact ((ENNReal.add_lt_add_iff_left (μ.measure_ne_top ⊤)).mpr lt).trans_le
    (add_le_add_left hn.le _)

include fit faith anti rows in
/-- Every row has a single deadline on a neighbourhood of the same
large closed event. The neighbourhood may depend on the row. -/
theorem neighbourhoods {δ : ℝ} (hd : 0 < δ) :
    ∃ U, (μ U).toReal < δ ∧ ∀ k, ∃ G n, G ⊔ U = ⊤ ∧ A k n ⊓ G = ⊥ := by
  obtain ⟨U, hu, h⟩ := ObservationFiltration.small_union (μ := μ) hd
    (fun k V => ∃ G n, G ⊔ V = ⊤ ∧ A k n ⊓ G = ⊥) (by
      intro k r hr
      obtain ⟨W, cov, ok⟩ := rows k
      obtain ⟨V, m, hv, top⟩ := finite_part fit faith cov hr
      have exists_bound (j) : ∃ n, A k n ⊓ partialSup W j = ⊥ := by
        induction j with
        | zero => exact ⟨0, by simp⟩
        | succ j ih =>
          obtain ⟨n, hn⟩ := ih
          obtain ⟨l, hl⟩ := ok j
          refine ⟨max l n, ?_⟩
          rw [partialSup_succ, inf_sup_left]
          exact bot_unique (sup_le
            ((inf_le_inf_right _ (anti k (le_max_left l n))).trans hl.le)
            ((inf_le_inf_right _ (anti k (le_max_right l n))).trans hn.le))
      obtain ⟨n, hn⟩ := exists_bound m
      exact ⟨V, hv, _, n, top, hn⟩)
  refine ⟨U, hu, fun k => ?_⟩
  obtain ⟨V, le, G, n, ht, hG⟩ := h k
  exact ⟨G, n, top_unique (ht.ge.trans (sup_le_sup_left le G)), hG⟩

include fit in
/-- An inclusion that fails still fails outside some small exception. -/
theorem escape {P : X → Prop}
    (small : ∀ δ : ℝ, 0 < δ → ∃ U, (μ U).toReal < δ ∧ P U)
    {B F : H} (bad : ¬ B ≤ F) : ∃ U, P U ∧ ¬ B ≤ F ⊔ J U := by
  choose U cost good using fun n : ℕ => small (1 / (n + 1 : ℝ)) (by positivity)
  obtain ⟨D, cov, c⟩ := cover_complements (faithful μ fit) J (mass_embed μ fit)
    cost (fun n => complemented μ fit (U n))
  by_contra! h
  apply bad
  rw [← inf_top_eq B, ← cov, SigmaFrame.inf_σSup_eq]
  exact σSup_le _ _ fun n => (c n).symm.inf_left_le_of_le_sup_right (h _ (good n))

include fit faith anti rows in
theorem small_off (δ : ℝ) (hd : 0 < δ) :
    ∃ U, (μ U).toReal < δ ∧ Off A U := by
  obtain ⟨U, hu, h⟩ := neighbourhoods fit faith anti rows hd
  refine ⟨U, hu, fun k => ?_⟩
  obtain ⟨G, n, ht, eq⟩ := h k
  exact ⟨n, by rw [← inf_top_eq (A k n), ← ht, inf_sup_left, eq, bot_sup_eq]; exact inf_le_right⟩

include fit faith anti rows in
/-- Preserve a sequence of failed comparisons outside a single good
exception. The i-th witness lies inside the first i+1 neighbourhoods.
Each row therefore has only finitely many additional constraints. -/
theorem reserve_comparisons {U : X} {G : ℕ → X} {n : ℕ → ℕ} (top : ∀ k, G k ⊔ U = ⊤)
    (off : ∀ k, A k (n k) ⊓ G k = ⊥) (R : ℕ → X)
    (inside : ∀ i k, k ≤ i → R i ≤ G k) (F : H) :
    ∃ E, Off A E ∧ E ≤ U ∧ ∀ i, J (R i) ≤ F ⊔ J E → J (R i) ≤ F := by
  have reserve (i) : ∃ T, Off A T ∧ (J (R i) ≤ F ⊔ J T → J (R i) ≤ F) := by
    by_cases h : J (R i) ≤ F
    · exact ⟨⊤, fun _ => ⟨0, le_top⟩, fun _ => h⟩
    obtain ⟨T, ok, ne⟩ := escape fit (small_off fit faith anti rows) h
    exact ⟨T, ok, fun e => (ne e).elim⟩
  choose T ok keep using reserve
  -- Row k must respect only the finitely many earlier reservations.
  choose m hm using fun i k => ok i k
  let N (k) := max (n k) ((Finset.range k).sup fun i => m i k)
  let E := σSup fun k => A k (N k)
  have early (k) : A k (N k) ⊓ G k = ⊥ := bot_unique
    ((inf_le_inf_right _ (anti k (le_max_left _ _))).trans (off k).le)
  have le : E ≤ U := by
    apply σSup_le
    intro k
    rw [← inf_top_eq (A k (N k)), ← top k, inf_sup_left, early, bot_sup_eq]
    exact inf_le_right
  have safe (i) : R i ⊓ E ≤ T i := by
    unfold E
    rw [SigmaFrame.inf_σSup_eq]
    apply σSup_le
    intro k
    by_cases h : i < k
    · have bound : m i k ≤ N k :=
        (Finset.le_sup (f := fun j => m j k) (Finset.mem_range.mpr h)).trans (le_max_right _ _)
      exact inf_le_right.trans ((anti k bound).trans (hm i k))
    have rg : R i ≤ G k :=
      inside i k (by omega)
    rw [inf_comm]
    exact ((inf_le_inf_left _ rg).trans (early k).le).trans bot_le
  refine ⟨E, fun k => ⟨N k, le_σSup (fun j => A j (N j)) k⟩, le, fun i rle => ?_⟩
  apply keep i
  rw [← inf_eq_left.mpr rle, inf_sup_left]
  exact sup_le_sup inf_le_right (by rw [← map_inf]; exact (J).monotone (safe i))

variable (basis : Certification.HasBasis X)

include fit faith anti rows basis in
/-- If a test is new, it is still new on some closed region with
deadlines for every row. Restriction to the complement of E is
expressed as equality after adjoining E to both sides. -/
theorem obstruct_trace {F : H} (fresh : F ∉ Set.range J) :
    ∃ E, Off A E ∧ ∀ V, F ⊔ J E ≠ J V ⊔ J E := by
  obtain ⟨I, sub, greatest⟩ := greatest_of_σSup faith (fun V => J V ≤ F)
    ⟨⊥, by rw [SigmaFrameHom.map_bot]; exact bot_le⟩
    (fun W h => by rw [SigmaFrameHom.map_σSup]; exact σSup_le _ _ h)
  have bad : ¬ F ≤ J I := fun le => fresh ⟨I, le_antisymm sub le⟩
  obtain ⟨U, good, gap⟩ := escape fit (fun _ => neighbourhoods fit faith anti rows) bad
  choose G n top off using good
  obtain ⟨B, detect⟩ := basis
  let L (i : ℕ) := (Finset.range (i+1)).inf G
  have covers (i) : L i ⊔ U = ⊤ := by
    unfold L
    rw [Finset.inf_sup_distrib_right]
    exact top_unique (Finset.le_inf fun k _ => (top k).ge)
  -- At basis test i, reserve a failure witness within the first i+1 neighbourhoods.
  let R (i) := B i ⊓ L i
  obtain ⟨E, goodE, le, protect⟩ := reserve_comparisons fit faith anti rows top off R
    (fun _ _ h => inf_le_right.trans (Finset.inf_le (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))) F
  refine ⟨E, goodE, fun V eq => ?_⟩
  have out : ¬ V ≤ I ⊔ U := by
    intro h
    apply gap
    have j := (J).monotone h
    rw [SigmaFrameHom.map_sup] at j
    exact (le_sup_left.trans eq.le).trans (sup_le j ((J).monotone le |>.trans le_sup_right))
  obtain ⟨i, hv, hi⟩ := detect V _ out
  have rle : J (R i) ≤ F ⊔ J E :=
    ((J).monotone (inf_le_left.trans hv)).trans (le_sup_left.trans eq.ge)
  have ri : R i ≤ I := greatest _ (protect i rle)
  apply hi
  rw [← inf_top_eq (B i), ← covers i, inf_sup_left]
  exact sup_le_sup ri inf_le_right

include fit in
theorem trace_of_decisions {E : X} {D : ℕ → X} (le : ∀ n, D n ≤ E)
    {F : H} (h : Test fit (decisions μ D) F) :
    ∃ V, F ⊔ J E = J V ⊔ J E := by
  obtain ⟨C, hc⟩ := complemented μ fit E
  choose Y hy using fun n => complemented μ fit (D n)
  let S (i : (Set.univ : Set ℕ)) : Clopen H := ⟨_, _, hy i.val⟩
  have bit (i) : price fit (decisions μ D i) = (S i).χ :=
    Version.unique fit (faithful μ fit) (price_spec fit _)
      (event_version _ _ (D i.val) (hy i.val))
  have side (i) : C ≤ (S i).elt ∨ C ≤ (S i).compl :=
    .inr ((hy i.val).Antitone hc ((J).monotone (le _)))
  obtain ⟨V, eq⟩ := report_on_piece fit (decisions μ D) S bit side ⟨F, h⟩
  change F ⊓ C = J V ⊓ C at eq
  refine ⟨V, ?_⟩
  have restore (B : H) : B ⊓ C ⊔ J E = B ⊔ J E := by
    rw [sup_inf_right, hc.symm.sup_eq_top, inf_top_eq]
  rw [← restore F, eq, restore]

/-- A countable cover by tests in S, each supporting every deadline.
S can be the image of any observer in the common event algebra. -/
def Solves (μ : SigmaValuation X) [IsFiniteValuation μ] (fit : IsFitted X)
    (A : ℕ → ℕ → X) (S : Set (Hull μ fit)) : Prop :=
  ∃ W : ℕ → Hull μ fit, σSup W = ⊤ ∧ ∀ i, W i ∈ S ∧ On A (embed μ fit) (W i)

/-- The information supplied by an integer with old open tails. -/
def Cheap (μ : SigmaValuation X) [IsFiniteValuation μ] (fit : IsFitted X)
    (ε : ℝ) (S : Set (Hull μ fit)) : Prop :=
  ∃ (D : ℕ → X) (a : Set ℕ →σ Space fit (decisions μ D)),
    S = tests μ fit D Set.univ ∧ Antitone D ∧
    Search.mean (law fit (decisions μ D)) a < ENNReal.ofReal ε ∧
    ∀ i, a (Set.Ioi i) = base fit (decisions μ D) (D i)

/-- On every old closed region supporting all deadlines, F agrees
with some old report. The report may depend on the region. -/
def TraceOpen (μ : SigmaValuation X) [IsFiniteValuation μ] (fit : IsFitted X)
    (A : ℕ → ℕ → X) (F : Hull μ fit) : Prop :=
  ∀ E, Off A E → ∃ V, F ⊔ embed μ fit E = embed μ fit V ⊔ embed μ fit E

include fit in
/-- Every good patch lies in a good old closed region. -/
theorem On.closed_region {W : H} (ok : On A J W) :
    ∃ E, Off A E ∧ J E ⊓ W = ⊥ := by
  choose n hn using ok
  let E := σSup fun k => A k (n k)
  have off : Off A E := fun k => ⟨n k, le_σSup (fun j => A j (n j)) k⟩
  have disj : J E ⊓ W = ⊥ := by
    unfold E
    rw [SigmaFrameHom.map_σSup, SigmaFrame.σSup_inf_eq]
    exact bot_unique (σSup_le _ _ fun k => (hn k).le)
  exact ⟨E, off, disj⟩

include fit in
theorem Solves.null {S : Set H} (solve : Solves μ fit A S) :
    μ.outerSub (exception A) = 0 := by
  obtain ⟨W, cov, ok⟩ := solve
  rw [← outer_pullback fit (fitted_boolean (hull_boolean fit)) J (mass_embed μ fit),
    remove_of_cover cov (fun i => (ok i).2), outerSub_bot]

include fit in
/-- Every solution closed under the indicated report operations must
contain every trace-open test. This direction uses no basis or mass estimate. -/
theorem TraceOpen.forced {F : H} (h : TraceOpen μ fit A F) {S : Set H}
    (solve : Solves μ fit A S)
    (cut : ∀ W ∈ S, ∀ V, J V ⊓ W ∈ S)
    (join : ∀ f : ℕ → H, (∀ i, f i ∈ S) → σSup f ∈ S) : F ∈ S := by
  obtain ⟨W, cov, ok⟩ := solve
  rw [← inf_top_eq F, ← cov, SigmaFrame.inf_σSup_eq]
  apply join
  intro i
  obtain ⟨E, off, disj⟩ := On.closed_region fit (ok i).2
  obtain ⟨V, eq⟩ := h E off
  have same := congrArg (fun B => B ⊓ W i) eq
  simp only [inf_sup_right, disj, sup_bot_eq] at same
  rw [same]
  exact cut _ (ok i).1 V

include fit anti in
/-- Keep the display constant off a prescribed good exception. -/
theorem cheap_trace
    (sm : ∀ δ : ℝ, 0 < δ → ∃ U, (μ U).toReal < δ ∧ Off A U)
    {E : X} (ok : Off A E)
    {ε : ℝ} (he : 0 < ε) :
    ∃ S, Cheap μ fit ε S ∧ Solves μ fit A S ∧
      ∀ F ∈ S, ∃ V, F ⊔ J E = J V ⊔ J E := by
  let P (U : X) := Off A U ∧ U ≤ E
  have meet (U V) (u : P U) (v : P V) : P (U ⊓ V) :=
    ⟨Off.inf anti u.1 v.1, inf_le_left.trans u.2⟩
  have small (δ : ℝ) (hd : 0 < δ) : ∃ U, (μ U).toReal < δ ∧ P U := by
    obtain ⟨V, hv, good⟩ := sm δ hd
    exact ⟨V ⊓ E, (ENNReal.toReal_mono (μ.measure_ne_top _) (μ.mono inf_le_left)).trans_lt hv,
      Off.inf anti good ok, inf_le_right⟩
  obtain ⟨D, a, mono, cost, cov, info⟩ := cheap_index fit meet small he
  let b := incl fit (decisions μ D)
  refine ⟨tests μ fit D Set.univ, ⟨D, a, rfl, mono, cost, fun i => (info i).2.1⟩,
    ⟨fun i => b (a (Set.Iic i)), by rw [← b.map_σSup, cov, b.map_top],
      fun i => ⟨(a (Set.Iic i)).property, ?_⟩⟩, ?_⟩
  · apply (info i).1.1.on (U := D i)
    exact (map_compl_pair b (info i).2.2).inf_eq_bot
  exact fun _ h => trace_of_decisions fit (fun i => (info i).1.2) h

include fit anti in
private theorem avoid_of_block
    (sm : ∀ δ : ℝ, 0 < δ → ∃ U, (μ U).toReal < δ ∧ Off A U)
    {F : H} {E : X} (ok : Off A E) (block : ∀ V, F ⊔ J E ≠ J V ⊔ J E)
    {ε : ℝ} (he : 0 < ε) :
    ∃ S, Cheap μ fit ε S ∧ Solves μ fit A S ∧ F ∉ S := by
  obtain ⟨S, cost, solved, tr⟩ := cheap_trace fit anti sm ok he
  refine ⟨S, cost, solved, fun h => ?_⟩
  obtain ⟨V, eq⟩ := tr F h
  exact block V eq

include fit anti in
/-- Exact test for forced reports. Even when individual rows lack local
deadlines, null persistent failure suffices. No countable basis is required. -/
theorem traceOpen_iff (null : μ.outerSub (exception A) = 0) (F : H)
    {ε : ℝ} (he : 0 < ε) :
    TraceOpen μ fit A F ↔ ∀ S, Cheap μ fit ε S → Solves μ fit A S → F ∈ S := by
  constructor
  · rintro S₀ S ⟨D, _, rfl, _⟩ solve
    exact TraceOpen.forced fit S₀ solve (fun _ h V => Test.meet (Test.old V) h)
      (fun f hf => Test.join f hf)
  intro h E ok
  by_contra! block
  obtain ⟨S, cost, solve, miss⟩ := avoid_of_block fit anti
    ((null_iff_off fit anti).mp null) ok block he
  exact miss (h S cost solve)

include fit faith anti rows basis in
/-- For each additional test, even a prescribed positive budget allows a
common deadline cover without making that test observable. -/
theorem cheap_avoid {F : H} (fresh : F ∉ Set.range J) {ε : ℝ} (he : 0 < ε) :
    ∃ S, Cheap μ fit ε S ∧ Solves μ fit A S ∧ F ∉ S := by
  obtain ⟨E, ok, block⟩ := obstruct_trace fit faith anti rows basis fresh
  exact avoid_of_block fit anti (small_off fit faith anti rows) ok block he

include fit faith anti rows basis in
/-- In any class admitting the old observer and the cheap integer
refinements, a least solution exists exactly when no change is needed.
All comparisons are inclusions of tests over the same measured hull. -/
theorem least_iff {ε : ℝ} (he : 0 < ε) (allowed : Set H → Prop)
    (old : allowed (Set.range J)) (accept : ∀ S, Cheap μ fit ε S → allowed S) :
    (∃ S, IsLeast {S | allowed S ∧ Set.range J ⊆ S ∧ Solves μ fit A S} S) ↔
      Solves μ fit A (Set.range J) := by
  constructor
  · rintro ⟨S, ⟨_, sub, solve⟩, least⟩
    have le : S ⊆ Set.range J := by
      intro F h
      by_contra fresh
      obtain ⟨T, cost, ok, omitF⟩ := cheap_avoid fit faith anti rows basis fresh he
      apply omitF
      refine least (a := T) ⟨accept T cost, ?_, ok⟩ h
      obtain ⟨D, _, rfl, _⟩ := cost
      rintro _ ⟨V, rfl⟩
      exact Test.old V
    rwa [Set.Subset.antisymm sub le]
  exact fun h => ⟨_, ⟨old, Set.Subset.rfl, h⟩, fun {_} hS => hS.2.1⟩

end
end LocaleLean.Integration.TailLaw
