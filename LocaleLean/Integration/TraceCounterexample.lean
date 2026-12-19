/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.AtomicTraces

/-! # The fitted part in the weakest-observer criterion is essential

Finite subsets of the naturals have the topology of agreement on finite
prefixes. Each binary question asks for one membership bit, with either
answer accepted on the dense set of even-cardinality inputs.

A good region contains at most one odd input. The trace family solves,
yet its fitted part has no nonempty good member.
-/

namespace LocaleLean.Integration.Atomic.Parity
open SigmaValuation Conditioning EventTask TailLaw
noncomputable section
abbrev Ω := Finset ℕ

def cylinder (n : ℕ) (x : Ω) : Set Ω := {y | ∀ i < n, i ∈ y ↔ i ∈ x}
def old : Set (Set Ω) := {U | ∀ x ∈ U, ∃ n, cylinder n x ⊆ U}

theorem self (n x) : x ∈ cylinder n x := fun _ _ => Iff.rfl

theorem clopen (n x) : cylinder n x ∈ old ∧ (cylinder n x)ᶜ ∈ old := by
  constructor
  · exact fun y hy => ⟨n, fun _ hz i hi => (hz i hi).trans (hy i hi)⟩
  exact fun y hy => ⟨n, fun _ hz h => hy fun i hi => (hz i hi).symm.trans (h i hi)⟩

theorem base : ClopenBasis old := by
  refine ⟨fun _ _ => ⟨0, Set.subset_univ _⟩, ?_, ?_, ?_, ?_⟩
  · intro U V u v x hx
    obtain ⟨m, hm⟩ := u x hx.1
    obtain ⟨n, hn⟩ := v x hx.2
    exact ⟨max m n, fun y hy =>
      ⟨hm (fun i hi => hy i (hi.trans_le (le_max_left _ _))),
        hn (fun i hi => hy i (hi.trans_le (le_max_right _ _)))⟩⟩
  · intro U h x hx
    obtain ⟨V, v, mem, le⟩ := h x hx
    obtain ⟨n, inside⟩ := v _ mem
    exact ⟨n, inside.trans le⟩
  · intro x y ne
    by_contra! h
    apply ne
    ext i
    have out := h (i+1)
    obtain ⟨z, hz, miss⟩ := Set.not_subset.mp out
    have e : z = x := not_not.mp miss
    subst z
    exact (hz i (Nat.lt_succ_self _)).symm
  intro U u x hx
  obtain ⟨n, le⟩ := u x hx
  exact ⟨_, (clopen n x).1, (clopen n x).2, self _ _, le⟩

theorem countably_based : Certification.HasBasis base.observer.Reports := by
  apply base.hasBasis (fun p : ℕ × Ω => cylinder p.1 p.2) (fun _ => (clopen _ _).1)
  intro U u x hx
  obtain ⟨n, le⟩ := u x hx
  exact ⟨(n, x), self n x, le⟩

def even : Set Ω := {x | x.card % 2 = 0}

theorem both {U} (u : U ∈ old) (nonempty : U.Nonempty) :
    (∃ x ∈ U, x ∈ even) ∧ (∃ y ∈ U, y ∉ even) := by
  obtain ⟨x, hx⟩ := nonempty
  obtain ⟨n, le⟩ := u x hx
  let k := max n (x.sup id + 1)
  have fresh : k ∉ x := by
    intro h
    have hi : k ≤ x.sup id := Finset.le_sup (f := id) h
    exact Nat.not_succ_le_self _ ((le_max_right _ _).trans hi)
  have mem : insert k x ∈ U := le (fun i hi => by
    simp [ne_of_lt (hi.trans_le (show n ≤ k from le_max_left _ _))])
  have flip : insert k x ∈ even ↔ x ∉ even := by
    change (insert k x).card % 2 = 0 ↔ ¬ x.card % 2 = 0
    rw [Finset.card_insert_of_notMem fresh]
    omega
  by_cases h : x ∈ even
  · exact ⟨⟨x, hx, h⟩, ⟨_, mem, fun b => flip.mp b h⟩⟩
  exact ⟨⟨_, mem, flip.mpr h⟩, ⟨x, hx, h⟩⟩

/-- At even inputs either answer is justified. At odd inputs the
membership test must be answered correctly. -/
def answer (k : ℕ) (b : Bool) : Set Ω :=
  {x | x ∈ even ∨ (k ∈ x ↔ b = true)}

theorem rows (k) : Covers old (fun U => ∃ b, U ⊆ answer k b) := by
  apply covers_iff.mpr
  intro x
  exact ⟨_, (clopen (k+1) x).1, self _ _, decide (k ∈ x), fun y hy =>
    .inr ((hy k (Nat.lt_succ_self _)).trans decide_eq_true_iff.symm)⟩

def good := supports answer
def piece (x : Ω) : Set Ω := even ∪ {x}

theorem piece_good (x) : piece x ∈ good := by
  intro k
  refine ⟨decide (k ∈ x), ?_⟩
  rintro y (h | h)
  · exact .inl h
  rw [show y = x from h]
  exact .inr decide_eq_true_iff.symm

theorem unique_odd {U} (u : U ∈ good) {x y} (hx : x ∈ U) (hy : y ∈ U)
    (xo : x ∉ even) (yo : y ∉ even) : x = y := by
  ext k
  obtain ⟨b, le⟩ := u k
  exact ((le hx).resolve_left xo).trans ((le hy).resolve_left yo).symm

theorem inside_piece {U} (u : U ∈ good) : ∃ x, U ⊆ piece x := by
  by_cases h : U ⊆ even
  · exact ⟨∅, h.trans Set.subset_union_left⟩
  obtain ⟨x, hx, xo⟩ := Set.not_subset.mp h
  exact ⟨x, fun y hy => or_iff_not_imp_left.mpr fun yo => unique_odd u hy hx yo xo⟩

/-- Retain the old tests on one piece and observe everything outside. -/
def solution (x) := traces base.observer.incl {piece x}
def shared := traces base.observer.incl good

theorem solves (x) : Solves good (solution x) := by
  change Covers (solution x) (fun U => U ∈ good)
  apply covers_iff.mpr
  intro y
  by_cases h : y ∈ piece x
  · exact ⟨_, base.trace_D _, h, piece_good _⟩
  have sub : {y} ⊆ piece y := Set.singleton_subset_iff.mpr (.inr rfl)
  exact ⟨{y}, base.trace_away _ (Set.disjoint_singleton_left.mpr h), rfl,
    hereditary answer sub (piece_good y)⟩

/-- The set-theoretic intersection of these countably many solutions
is exactly the family of tests with old traces on all good events. -/
theorem shared_iff (U : Set Ω) : U ∈ shared ↔ ∀ x, U ∈ solution x := by
  constructor
  · intro h x D eq
    rw [show D = piece x from eq]
    exact h _ (piece_good x)
  intro h D ok
  obtain ⟨x, le⟩ := inside_piece ok
  obtain ⟨V, eq⟩ := h x _ rfl
  exact ⟨V, by
    rw [← inf_eq_right.mpr (show D ≤ piece x from le), ← inf_assoc, eq, inf_assoc]⟩

theorem piece_shared (x) : piece x ∈ shared := by
  apply (shared_iff _).mpr
  intro y
  by_cases eq : y = x
  · subst y
    exact base.trace_D _
  by_cases e : y ∈ even
  · apply (base.trace_iff _).mpr
    exact fun a _ _ => ⟨_, base.full, trivial, fun b h =>
      .inl (h.2.elim id (fun t => (show b = y from t).symm ▸ e))⟩
  apply (base.trace_iff _).mpr
  intro a mem _
  have ne : a ≠ y := by
    rintro rfl
    exact eq (mem.resolve_left e)
  exact ⟨_, base.singleton y, ne, fun b h => .inl (h.2.resolve_right h.1)⟩

theorem shared_solves : Solves good shared := by
  change Covers shared (fun U => U ∈ good)
  exact covers_iff.mpr fun x => ⟨_, piece_shared x, .inr rfl, piece_good x⟩

/-- Every shared neighbourhood of x contains all the even inputs
in an old neighbourhood of x. -/
private theorem local_even {D : Set Ω} (d : D ∈ shared) {x} (hx : x ∈ D) :
    ∃ V ∈ old, x ∈ V ∧ V ∩ even ⊆ D := by
  obtain ⟨V, v, mem, le⟩ := (base.trace_iff (piece x)).mp
    ((shared_iff _).mp d x) x hx (.inr rfl)
  exact ⟨V, v, mem, fun y h => le ⟨h.1, .inl h.2⟩⟩

/-- A shared test covering the outside of a good region is dense
for the shared topology. No nonempty shared open can witness separation. -/
theorem dense_outside {F C D : Set Ω} (f : F ∈ good) (c : C ∈ shared) (d : D ∈ shared)
    (full : F ⊔ C = ⊤) (out : ¬ D ≤ ⊥) : ¬ D ⊓ C ≤ ⊥ := by
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr
    (show D ≠ ∅ from fun eq => out eq.le)
  obtain ⟨V, v, mem, sub⟩ := local_even d hx
  obtain ⟨a, ha, evenA⟩ := (both v ⟨x, mem⟩).1
  obtain ⟨z, le⟩ := inside_piece f
  obtain ⟨y, hy, odd⟩ : ∃ y ∈ V, y ∉ F := by
    by_cases hz : z ∈ even
    · obtain ⟨y, yv, yo⟩ := (both v ⟨a, ha⟩).2
      exact ⟨y, yv, fun h => yo ((show y = z from (le h).resolve_left yo).symm ▸ hz)⟩
    have ne : a ≠ z := fun e => hz (e ▸ evenA)
    obtain ⟨y, yv, yo⟩ := (both (base.inter v (base.singleton z)) ⟨a, ha, ne⟩).2
    exact ⟨y, yv.1, fun h => yv.2 ((le h).resolve_left yo)⟩
  have cy : y ∈ C := (show y ∈ F ∪ C from full.ge (Set.mem_univ y)).resolve_left odd
  obtain ⟨W, w, hit, inc⟩ := local_even c cy
  obtain ⟨b, ⟨bv, bw⟩, be⟩ := (both (base.inter v w) ⟨y, hy, hit⟩).1
  exact fun cap => cap (show b ∈ D ∩ C from ⟨sub ⟨bv, be⟩, inc ⟨bw, be⟩⟩)

theorem core_empty {F} (h : F ∈ fitCore shared) (f : F ∈ good) : F = ⊥ := by
  by_contra ne
  obtain ⟨C, D, c, d, full, out, cap⟩ := (fitCore_iff.mp h).2 ⊥ (fun le => ne (bot_unique le))
  exact dense_outside f (fitCore_subset _ c) (fitCore_subset _ d) full out cap

theorem core_fails : ¬ Solves good (fitCore shared) := by
  rintro ⟨W, cov, ok⟩
  exact top_ne_bot (cov.symm.trans (bot_unique (SigmaCompleteLattice.σSup_le _ _
    fun i => (core_empty (ok i).1 (ok i).2).le)))

/-- A common fitted lower bound of just these solutions already fails. -/
theorem no_fitted_below {ν : SigmaValuation (Set Ω)} [IsFiniteValuation ν]
    (faith : Random.IsFaithful ν) (I : ObservationInterior (Set Ω)) (r : I.Arises ν)
    (below : ∀ x, {F | I.box F = F} ⊆ solution x) :
    ¬ Solves good {F | I.box F = F} := by
  have sep := ((I.arises_iff faith (by infer_instance)).mp r).2
  have sh {F} (f : I.box F = F) : F ∈ shared := (shared_iff _).mpr fun x => below x f
  rintro ⟨W, cov, ok⟩
  apply (top_ne_bot : (⊤ : Set Ω) ≠ ⊥)
  rw [← cov]
  apply bot_unique
  apply SigmaCompleteLattice.σSup_le
  intro i
  by_contra bad
  obtain ⟨C, D, c, d, full, out, cap⟩ := sep _ _ (ok i).1 (bot_unique (I.le ⊥)) bad
  exact dense_outside (ok i).2 (sh c) (sh d) full out cap

/-- Literal nonexistence of a least fitted solution in the atomic model. -/
theorem no_least {ν : SigmaValuation (Set Ω)} [IsFiniteValuation ν]
    (faith : Random.IsFaithful ν) :
    ¬ ∃ S, IsLeast {T : Set (Set Ω) | old ⊆ T ∧ Solves good T ∧
      ∃ I : ObservationInterior (Set Ω), I.Arises ν ∧ T = {F | I.box F = F}} S := by
  rintro ⟨_, ⟨_, sol, I, r, rfl⟩, least⟩
  apply no_fitted_below faith I r _ sol
  intro x
  apply least
  refine ⟨fun U u => ?_, solves x, (base.trace_basis (piece x)).observer,
    (base.trace_basis _).arises faith, ?_⟩
  · exact (trace_family base.observer.incl {piece x}).old ⟨U, (base.fixed _).mpr u⟩
  ext U
  exact ((base.trace_basis _).fixed U).symm

/-- All of these are fitted solving observers on the same probability
algebra. Their shared tests solve but their fitted part fails. -/
theorem strict :
    ∃ ν : SigmaValuation (Set Ω), IsProbabilityValuation ν ∧ Random.IsFaithful ν ∧
      base.observer.Arises ν ∧
      (∀ x, (base.trace_basis (piece x)).observer.Arises ν ∧ Solves good (solution x)) ∧
      Solves good shared ∧ ¬ Solves good (fitCore shared) := by
  obtain ⟨ν, prob, faith⟩ := probability Ω
  let _ : IsProbabilityValuation ν := prob
  exact ⟨ν, prob, faith, base.arises faith,
    fun x => ⟨(base.trace_basis _).arises faith, solves x⟩, shared_solves, core_fails⟩

end
end LocaleLean.Integration.Atomic.Parity
