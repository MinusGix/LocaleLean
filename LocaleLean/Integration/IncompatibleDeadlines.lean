/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.AtomicObservers

/-! # Two one-bit solutions with no common solving coarsening

The limit point sees every sufficiently late row. Each row contains
countably many convergent sequences. One decision isolates the limit
point. Another separates the sequence limits from the isolated terms.
The two solution families have no common solving subfamily.
-/

namespace LocaleLean.Integration.Atomic.Fan
open Conditioning SigmaValuation
noncomputable section

abbrev Ω := Option (ℕ × ℕ × Option ℕ)
abbrev root : Ω := none
abbrev node (k m : ℕ) : Ω := some (k, m, none)
abbrev tip (k m r : ℕ) : Ω := some (k, m, some r)

def old : Set (Set Ω) :=
  {U | (root ∈ U → ∃ b, ∀ k ≥ b, ∀ m r, some (k, m, r) ∈ U) ∧
       ∀ k m, node k m ∈ U → ∃ b, ∀ r ≥ b, tip k m r ∈ U}

def tail (b : ℕ) : Set Ω := Set.ofPred fun
  | none => True
  | some (k, _, _) => b ≤ k

def branch (i j b : ℕ) : Set Ω := Set.ofPred fun
  | none => False
  | some (k, m, r) => k = i ∧ m = j ∧ ∀ l, r = some l → b ≤ l

theorem tail_clopen (b) : tail b ∈ old ∧ (tail b)ᶜ ∈ old := by
  exact ⟨⟨fun _ => ⟨b, fun _ le _ _ => le⟩, fun _ _ h => ⟨0, fun _ _ => h⟩⟩,
    fun h => (h trivial).elim, fun _ _ h => ⟨0, fun _ _ => h⟩⟩

theorem branch_clopen (i j b) : branch i j b ∈ old ∧ (branch i j b)ᶜ ∈ old := by
  constructor
  · exact ⟨fun h => False.elim h, fun _ _ h =>
      ⟨b, fun _ le => ⟨h.1, h.2.1, by simpa using le⟩⟩⟩
  refine ⟨fun _ => ⟨i+1, fun k le m r h => ?_⟩,
    fun k m h => ⟨0, fun r _ hr => h ⟨hr.1, hr.2.1, by simp⟩⟩⟩
  exact (Nat.ne_of_gt le) h.1

theorem tip_clopen (i j l) : {tip i j l} ∈ old ∧ {tip i j l}ᶜ ∈ old := by
  constructor
  · exact ⟨fun h => by simp [root, tip] at h, fun k m h => by simp [node, tip] at h⟩
  refine ⟨fun _ => ⟨i+1, fun k le m r => ?_⟩, fun k m _ => ⟨l+1, fun r le => ?_⟩⟩
  · simp [tip, Nat.ne_of_gt le]
  simp [tip, Nat.ne_of_gt le]

abbrev Index := ℕ ⊕ (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)

def basic : Index → Set Ω
  | .inl b => tail b
  | .inr (.inl (i, j, b)) => branch i j b
  | .inr (.inr (i, j, l)) => {tip i j l}

theorem basic_clopen (i) : basic i ∈ old ∧ (basic i)ᶜ ∈ old := by
  rcases i with b | (⟨i, j, b⟩ | ⟨i, j, l⟩)
  · exact tail_clopen _
  · exact branch_clopen _ _ _
  exact tip_clopen _ _ _

theorem basic_inside (U : Set Ω) (u : U ∈ old) (x) (hx : x ∈ U) :
    ∃ i, x ∈ basic i ∧ basic i ⊆ U := by
  rcases x with _ | ⟨k, m, _ | r⟩
  · obtain ⟨b, all⟩ := u.1 hx
    refine ⟨.inl b, trivial, ?_⟩
    rintro (_ | ⟨i, j, l⟩) h
    · exact hx
    exact all i h j l
  · obtain ⟨b, all⟩ := u.2 k m hx
    refine ⟨.inr (.inl (k, m, b)), ⟨rfl, rfl, by simp⟩, ?_⟩
    rintro (_ | ⟨i, j, l⟩) h
    · exact False.elim h
    obtain ⟨rfl, rfl, le⟩ := h
    cases l with
    | none => exact hx
    | some r => exact all _ (le r rfl)
  exact ⟨.inr (.inr (k, m, r)), rfl, Set.singleton_subset_iff.mpr hx⟩

theorem base : ClopenBasis old := by
  refine ⟨⟨fun _ => ⟨0, fun _ _ _ _ => trivial⟩, fun _ _ _ => ⟨0, fun _ _ => trivial⟩⟩,
    ?_, ?_, ?_, ?_⟩
  · intro U V u v
    constructor
    · intro h
      obtain ⟨a, ha⟩ := u.1 h.1
      obtain ⟨b, hb⟩ := v.1 h.2
      exact ⟨max a b, fun k le m r => ⟨ha k (le_of_max_le_left le) m r,
        hb k (le_of_max_le_right le) m r⟩⟩
    intro k m h
    obtain ⟨a, ha⟩ := u.2 k m h.1
    obtain ⟨b, hb⟩ := v.2 k m h.2
    exact ⟨max a b, fun r le => ⟨ha r (le_of_max_le_left le), hb r (le_of_max_le_right le)⟩⟩
  · intro U h
    constructor
    · intro hx
      obtain ⟨V, v, mem, le⟩ := h root hx
      obtain ⟨b, all⟩ := v.1 mem
      exact ⟨b, fun k hk m r => le (all k hk m r)⟩
    intro k m hx
    obtain ⟨V, v, mem, le⟩ := h (node k m) hx
    obtain ⟨b, all⟩ := v.2 k m mem
    exact ⟨b, fun r hr => le (all r hr)⟩
  · rintro (_ | ⟨i, j, _ | r⟩)
    · exact ⟨fun h => (h rfl).elim, fun _ _ _ => ⟨0, fun _ _ => by simp [tip]⟩⟩
    · exact ⟨fun _ => ⟨i+1, fun k le _ _ => by simp [Nat.ne_of_gt le]⟩,
        fun _ _ _ => ⟨0, fun _ _ => by simp [tip]⟩⟩
    exact (tip_clopen _ _ _).2
  intro U u x hx
  obtain ⟨i, mem, le⟩ := basic_inside U u x hx
  exact ⟨_, (basic_clopen i).1, (basic_clopen i).2, mem, le⟩

theorem countably_based : Certification.HasBasis base.observer.Reports :=
  base.hasBasis basic (fun i => (basic_clopen i).1) basic_inside

/-- Row k asks for a bound on the branch numbers of isolated terms
from that row. Nodes and the root violate no requirement. -/
def alarm (k n : ℕ) : Set Ω := {x | ∃ m > n, ∃ r, tip k m r = x}

theorem decreasing (k) : Antitone (alarm k) :=
  fun _ _ le _ ⟨m, gt, r, eq⟩ => ⟨m, le.trans_lt gt, r, eq⟩

theorem alarm_open (k n) : alarm k n ∈ old := by
  apply base.local_mem
  rintro _ ⟨m, high, r, rfl⟩
  exact ⟨_, (tip_clopen k m r).1, rfl, Set.singleton_subset_iff.mpr ⟨_, high, r, rfl⟩⟩

theorem alarm_not_decided (k n) : (alarm k n)ᶜ ∉ old := by
  intro h
  have mem : node k (n+1) ∈ (alarm k n)ᶜ := by
    rintro ⟨m, _, r, eq⟩
    simp [tip, node] at eq
  obtain ⟨b, all⟩ := h.2 _ _ mem
  exact all b le_rfl ⟨_, Nat.lt_succ_self n, b, rfl⟩

def answers (k : ℕ) (U : Set Ω) : Prop := ∃ n, alarm k n ⊓ U = ⊥
def good (U : Set Ω) : Prop := ∀ k, answers k U

theorem answers_iff (k U) : answers k U ↔ ∃ n, ∀ m r, tip k m r ∈ U → m ≤ n := by
  constructor
  · rintro ⟨n, eq⟩
    exact ⟨n, fun m r mem => le_of_not_gt fun gt =>
      (Set.disjoint_left.mp (disjoint_iff.mpr eq) ⟨m, gt, r, rfl⟩ mem)⟩
  rintro ⟨n, bound⟩
  refine ⟨n, disjoint_iff.mp (Set.disjoint_left.mpr ?_)⟩
  rintro _ ⟨m, gt, r, rfl⟩ mem
  exact gt.not_ge (bound _ _ mem)

theorem branch_good (i j b) : good (branch i j b) :=
  fun k => (answers_iff k _).mpr ⟨j, fun _ _ mem => mem.2.1.le⟩

theorem rows (k) : Covers old (answers k) := by
  apply covers_iff.mpr
  rintro (_ | ⟨i, j, r⟩)
  · refine ⟨_, (tail_clopen (k+1)).1, trivial, (answers_iff _ _).mpr ⟨0, ?_⟩⟩
    exact fun m r mem => ((Nat.lt_irrefl k) mem).elim
  exact ⟨_, (branch_clopen i j 0).1, ⟨rfl, rfl, fun _ _ => Nat.zero_le _⟩,
    branch_good _ _ _ k⟩

/-- Root and all the sequence limits. -/
def limits : Set Ω := Set.ofPred fun
  | none => True
  | some (_, _, r) => r = none

theorem terms_open : limitsᶜ ∈ old :=
  ⟨fun h => (h trivial).elim, fun _ _ h => (h rfl).elim⟩

theorem solves_of_root {D : Set Ω} (mem : root ∈ D)
    (no : ∀ k m r, tip k m r ∉ D) : Covers (splitBy old D) good := by
  apply covers_iff.mpr
  rintro (_ | ⟨i, j, r⟩)
  · exact ⟨_, splitBy.yes base D, mem,
      fun k => (answers_iff _ _).mpr ⟨0, fun m l h => (no k m l h).elim⟩⟩
  exact ⟨_, splitBy.old D (branch_clopen i j 0).1, ⟨rfl, rfl, fun _ _ => Nat.zero_le _⟩,
    branch_good _ _ _⟩

theorem root_solves : Covers (splitBy old {root}) good :=
  solves_of_root rfl fun _ _ _ => by simp [root, tip]

theorem limits_solve : Covers (splitBy old limits) good :=
  solves_of_root trivial fun _ _ _ h => by cases h

/-- A shared report around the root must contain every node of some
row. Around each such node it must contain a term of that branch.
This makes the chosen row unbounded. -/
theorem no_common :
    ¬ Covers (splitBy old {root} ∩ splitBy old limits) good := by
  intro solve
  obtain ⟨U, ⟨left, right⟩, mem, ok⟩ := covers_iff.mp solve root
  obtain ⟨V, v, hv, sub⟩ := right root mem
  obtain ⟨k, all⟩ := v.1 hv
  obtain ⟨n, bound⟩ := (answers_iff _ _).mp (ok k)
  have hit : node k (n+1) ∈ U :=
    sub _ (all k le_rfl _ _) (iff_of_true rfl trivial)
  obtain ⟨W, w, hw, le⟩ := left _ hit
  obtain ⟨r, later⟩ := w.2 _ _ hw
  have inside : tip k (n+1) r ∈ U := le _ (later r le_rfl) (by simp [root, tip, node])
  exact Nat.not_succ_le_self _ (bound _ _ inside)

/-- Both one-bit solutions and the base arise on one faithful Boolean
probability algebra. Each requested bit is the complement of an old open. -/
theorem incompatible :
    ∃ ν : SigmaValuation (Set Ω), IsProbabilityValuation ν ∧ Random.IsFaithful ν ∧
      base.observer.Arises ν ∧ (base.split {root}).observer.Arises ν ∧
      (base.split limits).observer.Arises ν ∧
      {root}ᶜ ∈ old ∧ limitsᶜ ∈ old ∧
      (∀ k, Covers old (answers k)) ∧ Covers (splitBy old {root}) good ∧
      Covers (splitBy old limits) good ∧
      ¬ Covers (splitBy old {root} ∩ splitBy old limits) good := by
  obtain ⟨ν, prob, faith⟩ := probability Ω
  let _ : IsProbabilityValuation ν := prob
  exact ⟨ν, prob, faith, base.arises faith, (base.split _).arises faith,
    (base.split _).arises faith, base.singleton _, terms_open,
    rows, root_solves, limits_solve, no_common⟩

end
end LocaleLean.Integration.Atomic.Fan
