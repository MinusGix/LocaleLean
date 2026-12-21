/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.SigmaFrame

/-! # When do individual covers admit a common refinement?

A question specifies a downward closed predicate on patches. For
countably based σ-frames, promotion for every sequence from a class of
questions is equivalent to a single countable cover working for the
whole class, even if that class is uncountable.
-/

namespace LocaleLean.Integration.Certification
open SigmaCompleteLattice
universe u v
variable {X : Type u} [SigmaFrame X] {Q : Type v}

/-- A countable family detecting every failed inclusion of opens. -/
def HasBasis (X : Type u) [SigmaFrame X] : Prop :=
  ∃ B : ℕ → X, ∀ V U : X, ¬ V ≤ U → ∃ i, B i ≤ V ∧ ¬ B i ≤ U

/-- Every patch of the cover supports all questions. Answers may depend
on both the patch and the question. -/
def Common (P : Q → X → Prop) : Prop :=
  ∃ W : ℕ → X, σSup W = ⊤ ∧ ∀ i q, P q (W i)

/-- If no universal cover exists, choose one defeating question per
unsuitable basic open. Together these already prevent a common cover. -/
theorem promotion_iff (basis : HasBasis X) (P : Q → X → Prop)
    (down : ∀ q U V, U ≤ V → P q V → P q U)
    (available : ∀ q, ∃ W : ℕ → X, σSup W = ⊤ ∧ ∀ i, P q (W i)) :
    (∀ f : ℕ → Q, Common (fun n => P (f n))) ↔ Common P := by
  classical
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨B, detect⟩ := basis
    rcases isEmpty_or_nonempty Q with empty | ⟨⟨q₀⟩⟩
    · exact ⟨fun _ => ⊤, σSup_const _, fun _ q => isEmptyElim q⟩
    have test (i) : ∃ q, P q (B i) → ∀ r, P r (B i) := by
      by_cases ok : ∀ r, P r (B i)
      · exact ⟨q₀, fun _ => ok⟩
      obtain ⟨q, bad⟩ := not_forall.mp ok
      exact ⟨q, fun e => (bad e).elim⟩
    choose f force using test
    obtain ⟨V, cov, good⟩ := h f
    let W := fun i => if ∀ q, P q (B i) then B i else ⊥
    refine ⟨W, top_unique ?_, fun i q => ?_⟩
    · rw [← cov]
      apply σSup_le
      intro j
      by_contra bad
      obtain ⟨i, sub, out⟩ := detect _ _ bad
      have all := force i (down _ _ _ sub (good j i))
      exact out ((show B i = W i from (ite_eq_left all).symm).le.trans (le_σSup W i))
    unfold W
    split
    next ok => exact ok q
    obtain ⟨U, _, hu⟩ := available q
    exact down q _ _ bot_le (hu 0)
  rintro ⟨W, cov, good⟩ f
  exact ⟨W, cov, fun i n => good i (f n)⟩

/-- A question with a countable menu of open answer regions. -/
def Supports (U : ℕ → X) (W : X) : Prop := ∃ a, W ≤ U a

/-- For increasing answer regions, universal promotion means exactly
that the top is covered by opens way below it for increasing sequences. -/
theorem increasing_iff (basis : HasBasis X) :
    (∀ U : ℕ → ℕ → X, (∀ k, Monotone (U k)) → (∀ k, σSup (U k) = ⊤) →
      Common (fun k => Supports (U k))) ↔
    ∃ W : ℕ → X, σSup W = ⊤ ∧
      ∀ i (U : ℕ → X), Monotone U → σSup U = ⊤ → Supports U (W i) := by
  let R := {U : ℕ → X // Monotone U ∧ σSup U = ⊤}
  constructor
  · intro h
    have all := (promotion_iff basis (fun q : R => Supports q.val)
      (by rintro q U V le ⟨a, ha⟩; exact ⟨a, le.trans ha⟩)
      (fun q => ⟨q.val, q.property.2, fun n => ⟨n, le_rfl⟩⟩)).mp
        (fun f => h (fun i => (f i).val) (fun i => (f i).property.1)
          (fun i => (f i).property.2))
    obtain ⟨W, cov, ok⟩ := all
    exact ⟨W, cov, fun i U m c => ok i ⟨U, m, c⟩⟩
  rintro ⟨W, cov, ok⟩ U m c
  exact ⟨W, cov, fun i k => ok i (U k) (m k) (c k)⟩

theorem refine_cover {W : ℕ → X} (cov : σSup W = ⊤)
    (V : ℕ → ℕ → X) (full : ∀ i, σSup (V i) = ⊤) :
    σSup (fun p : ℕ => W p.unpair.1 ⊓ V p.unpair.1 p.unpair.2) = ⊤ := by
  apply top_unique
  rw [← cov]
  apply σSup_le
  intro i
  rw [← inf_top_eq (W i), ← full i, SigmaFrame.inf_σSup_eq]
  apply σSup_le
  intro j
  simpa only [Nat.unpair_pair] using le_σSup
    (fun p : ℕ => W p.unpair.1 ⊓ V p.unpair.1 p.unpair.2) (Nat.pair i j)

theorem finite_rows {U : ℕ → ℕ → X} (cov : ∀ k, σSup (U k) = ⊤) (m : ℕ) :
    ∃ W : ℕ → X, σSup W = ⊤ ∧ ∀ i k, k < m → Supports (U k) (W i) := by
  induction m with
  | zero => exact ⟨fun _ => ⊤, σSup_const _, fun _ k h => (Nat.not_lt_zero k h).elim⟩
  | succ m ih =>
    obtain ⟨W, full, ok⟩ := ih
    refine ⟨_, refine_cover full (fun _ => U m) (fun _ => cov m), fun i k h => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with lt | rfl
    · obtain ⟨a, ha⟩ := ok i.unpair.1 k lt
      exact ⟨a, inf_le_left.trans ha⟩
    exact ⟨i.unpair.2, inf_le_right⟩

/-- A single schedule can serve every patch eventually. Conversely the
omitted finite prefixes can be handled by refining the individual patches.
This criterion for one array needs neither a basis nor a valuation. -/
theorem common_iff_eventually {U : ℕ → ℕ → X} (mono : ∀ k, Monotone (U k))
    (cov : ∀ k, σSup (U k) = ⊤) :
    Common (fun k => Supports (U k)) ↔
      ∃ (f : ℕ → ℕ) (W : ℕ → X), σSup W = ⊤ ∧
        ∀ i, ∃ m, ∀ k ≥ m, W i ≤ U k (f k) := by
  constructor
  · rintro ⟨W, full, ok⟩
    choose n hn using fun i k => (show ∃ a, W i ≤ U k a from ok i k)
    have bound (k m : ℕ) : ∃ b, ∀ i ≤ m, n i k ≤ b := by
      induction m with
      | zero => exact ⟨n 0 k, fun i le => by rw [Nat.eq_zero_of_le_zero le]⟩
      | succ m ih =>
        obtain ⟨b, hb⟩ := ih
        refine ⟨max b (n (m+1) k), fun i le => ?_⟩
        rcases Nat.lt_or_eq_of_le le with lt | rfl
        · exact (hb _ (Nat.le_of_lt_succ lt)).trans (le_max_left _ _)
        exact le_max_right _ _
    choose f hf using fun k => bound k k
    exact ⟨f, W, full, fun i => ⟨i, fun k le => (hn i k).trans (mono k (hf k i le))⟩⟩
  rintro ⟨f, W, full, ok⟩
  choose m tail using ok
  choose V top head using fun i => finite_rows cov (m i)
  refine ⟨_, refine_cover full V top, fun p k => ?_⟩
  rcases lt_or_ge k (m p.unpair.1) with lt | ge
  · obtain ⟨a, ha⟩ := head p.unpair.1 p.unpair.2 k lt
    exact ⟨a, inf_le_right.trans ha⟩
  exact ⟨f k, inf_le_left.trans (tail _ _ ge)⟩

end LocaleLean.Integration.Certification
