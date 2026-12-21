/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ScheduledObserver

/-! # Lower bounds on schedules of coarser observers

Suppose every row is locally solvable but a single cover does not suffice.
For every rate f there is a cheap solution on which every eventual
schedule g must exceed f after a fixed reindexing and finite maxima.
This direction works for arbitrary decreasing open alarms.
-/

namespace LocaleLean.Integration.TailLaw
open SigmaCompleteLattice SigmaValuation Conditioning
open SigmaSublocale (IsFitted)
open Filter (atTop)
open scoped Filter
noncomputable section
universe u
variable {X : Type u} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]
  (fit : IsFitted X) (faith : Random.IsFaithful μ) {A : ℕ → ℕ → X}
  (anti : ∀ k, Antitone (A k)) (rows : ∀ k, Deadlines SigmaFrameHom.id (A k))
  (basis : Certification.HasBasis X)
  (fails : ¬ Solves μ fit A (Set.range (embed μ fit)))

local notation "H" => Hull μ fit
local notation "J" => embed μ fit

include fit faith fails in
/-- The union of all old good opens is proper. -/
private theorem old_gap :
    ∃ Q : X, ¬ (⊤ : H) ≤ J Q ∧ ∀ V, ¬ V ≤ Q → ∃ k, ∀ n, A k n ⊓ V ≠ ⊥ := by
  obtain ⟨W, ok, le⟩ := countable_join faith {V | On A SigmaFrameHom.id V}
  refine ⟨σSup W, fun full => fails ?_, fun V bad => ?_⟩
  · refine ⟨fun i => J (W i), by rw [← SigmaFrameHom.map_σSup]; exact top_unique full,
      fun i => ⟨⟨_, rfl⟩, fun k => ?_⟩⟩
    rcases ok i with good | z
    · obtain ⟨n, off⟩ := (show On A SigmaFrameHom.id (W i) from good) k
      exact ⟨n, by rw [← map_inf, show A k n ⊓ W i = ⊥ from off, SigmaFrameHom.map_bot]⟩
    exact ⟨0, by simp only [z, SigmaFrameHom.map_bot, inf_bot_eq]⟩
  by_contra! all
  exact bad (le V all)

include fit faith anti rows basis fails in
/-- For every basic open escaping Q, reserve arbitrarily late
violations in a fixed sequence of rows. The rows are chosen before
the requested rates. The closed region may depend on the rates. -/
private theorem late_tests :
    ∃ (Q : X) (B : ℕ → X) (K : ℕ → ℕ), ¬ (⊤ : H) ≤ J Q ∧
      (∀ V, ¬ V ≤ Q → ∃ i, B i ≤ V ∧ ¬ B i ≤ Q) ∧
      ∀ f : ℕ → ℕ, ∃ E, Off A E ∧ E ≤ Q ∧
        ∀ p : ℕ, ¬ B p.unpair.2 ≤ Q → p < K p ∧
          ¬ J (A (K p) (f p.unpair.1) ⊓ B p.unpair.2) ≤ J E := by
  classical
  obtain ⟨I, bad, late⟩ := old_gap fit faith fails
  obtain ⟨U, good, gap⟩ := escape fit (fun _ => neighbourhoods fit faith anti rows) bad
  choose G n top off using good
  obtain ⟨B, detect⟩ := basis
  let Q := I ⊔ U
  let L (p : ℕ) := (Finset.range (p+1)).inf G
  let R (p : ℕ) := B p.unpair.2 ⊓ L p
  have inside (p k : ℕ) (h : k ≤ p) : R p ≤ G k :=
    inf_le_right.trans (Finset.inf_le (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))
  have find (p : ℕ) : ∃ k, ¬ B p.unpair.2 ≤ Q → p < k ∧ ∀ m, A k m ⊓ R p ≠ ⊥ := by
    by_cases sub : B p.unpair.2 ≤ Q
    · exact ⟨0, fun h => (h sub).elim⟩
    have out : ¬ R p ≤ I := by
      intro le
      apply sub
      have cov : L p ⊔ U = ⊤ := by
        unfold L
        rw [Finset.inf_sup_distrib_right]
        exact top_unique (Finset.le_inf fun k _ => (top k).ge)
      rw [← inf_top_eq (B p.unpair.2), ← cov, inf_sup_left]
      exact sup_le_sup le inf_le_right
    obtain ⟨k, hk⟩ := late _ out
    exact ⟨k, fun _ => ⟨lt_of_not_ge fun le => hk (n k) (bot_unique
      ((inf_le_inf_left _ (inside p k le)).trans (off k).le)), hk⟩⟩
  choose K keep using find
  refine ⟨Q, B, K, by unfold Q; rw [SigmaFrameHom.map_sup]; exact gap,
    fun V => detect V Q, fun f => ?_⟩
  let P (p : ℕ) := A (K p) (f p.unpair.1) ⊓ R p
  obtain ⟨E, ok, sub, preserve⟩ := reserve_comparisons fit faith anti rows top off P
    (fun p k h => inf_le_right.trans (inside p k h)) ⊥
  refine ⟨E, ok, sub.trans le_sup_right, fun p h => ⟨(keep p h).1, fun le => ?_⟩⟩
  have ne : P p ≠ ⊥ := (keep p h).2 _
  have z : J (P p) ≤ ⊥ := preserve p (by
    rw [bot_sup_eq]
    exact ((J).monotone (inf_le_inf_left _ inf_le_left)).trans le)
  exact ne (injective_of_faithful μ fit faith (by rw [bot_unique z, SigmaFrameHom.map_bot]))

/-- Read finitely many entries of g in the fixed rows indexed by K. -/
def collect (K g : ℕ → ℕ) (j : ℕ) :=
  (Finset.range (j+1)).sup fun i => g (K (Nat.pair j i))

include fit faith anti rows basis fails in
/-- Arbitrarily small label costs are compatible with arbitrarily
demanding schedules. Every coarser solution inherits this constraint. -/
theorem slow_schedules :
    ∃ K, ∀ (f : ℕ → ℕ) (ε : ℝ), 0 < ε → ∃ S, Cheap μ fit ε S ∧ Solves μ fit A S ∧
      ∀ g, Admits μ fit A S g → ∀ᶠ j in atTop, f j < collect K g j := by
  obtain ⟨Q, B, K, gap, detect, keep⟩ := late_tests fit faith anti rows basis fails
  refine ⟨K, fun f ε he => ?_⟩
  obtain ⟨E, ok, sub, late⟩ := keep f
  obtain ⟨S, cost, good, tr⟩ :=
    cheap_trace fit anti (small_off fit faith anti rows) ok he
  refine ⟨S, cost, good, fun g adm => ?_⟩
  obtain ⟨W, cov, all⟩ := adm
  obtain ⟨l, bad⟩ : ∃ l, ¬ W l ≤ J Q := by
    by_contra! le
    exact gap (cov.ge.trans (σSup_le _ _ le))
  obtain ⟨V, eq⟩ := tr _ (all l).1
  have out : ¬ V ≤ Q := fun le => bad
    ((le_sup_left.trans eq.le).trans (sup_le ((J).monotone le) ((J).monotone sub)))
  obtain ⟨i, small, hit⟩ := detect V out
  obtain ⟨m, stop⟩ := (all l).2
  apply Filter.eventually_atTop.mpr
  refine ⟨max i m, fun j hj => ?_⟩
  have h := late (Nat.pair j i)
  simp only [Nat.unpair_pair] at h
  obtain ⟨large, ne⟩ := h hit
  let k := K (Nat.pair j i)
  have le : m ≤ k := (le_of_max_le_right hj).trans ((Nat.left_le_pair j i).trans large.le)
  have lt : f j < g k := by
    by_contra! early
    apply ne
    rw [map_inf]
    have incl : J (B i) ≤ W l ⊔ J E :=
      ((J).monotone small).trans (le_sup_left.trans eq.ge)
    refine (inf_le_inf ((J).monotone (anti k early)) incl).trans ?_
    rw [inf_sup_left, stop k le, bot_sup_eq]
    exact inf_le_right
  exact lt.trans_le (Finset.le_sup (f := fun n => g (K (Nat.pair j n)))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_of_max_le_left hj))))

end
end LocaleLean.Integration.TailLaw
