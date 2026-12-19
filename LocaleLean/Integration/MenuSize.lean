/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.SlowPieces

/-! # Size of the family of sufficient regions

Each row has countably many increasing validity regions and is
already available. If common certification fails even with priority
search, the least number of countable menus needed to exhaust the
task is the dominating number. This holds even if priority search
is permitted in the exhaustion.
-/

namespace LocaleLean.Integration.EventTask
open SigmaCompleteLattice SigmaValuation Conditioning TailLaw Filter
noncomputable section
universe u w

/-- Record possible index types, avoiding any cardinal arithmetic
or assumptions on the continuum. -/
def DominatingIndex (ι : Type w) : Prop :=
  ∃ h : ι → ℕ → ℕ, ∀ f, ∃ i, Dominates f (h i)

theorem not_countable_index : ¬ DominatingIndex ℕ := by
  rintro ⟨g, all⟩
  let f k := (Finset.range (k+1)).sup (fun n => g n k) + 1
  obtain ⟨i, bound⟩ := all f
  obtain ⟨m, after⟩ := eventually_atTop.mp bound
  let k := max m i
  have le : g i k ≤ (Finset.range (k+1)).sup fun n => g n k :=
    Finset.le_sup (f := fun n => g n k) (Finset.mem_range.mpr
      (Nat.lt_succ_of_le (le_max_right _ _)))
  exact (Nat.not_succ_le_self _) ((after k (le_max_left _ _)).trans le)

variable {X B : Type u} [SigmaFrame X] [SigmaFrame B]
    {b : X →σ B} {ν : SigmaValuation B} [IsFiniteValuation ν]
    {P : LowerSet B} {v : ℕ → ℕ → B} {ι : Type w}

/-- Pool all the answers in a family of countable menus. -/
def pool (W : ι → ℕ → B) : LowerSet B where
  carrier := {D | ∃ i n, D ≤ W i n}
  lower' := by rintro D E le ⟨i, n, sub⟩; exact ⟨i, n, le.trans sub⟩

theorem pool_le_iff {W : ι → ℕ → B} : pool W ≤ P ↔ ∀ i n, W i n ∈ P := by
  refine ⟨fun le i n => le (show W i n ∈ pool W from ⟨i, n, le_rfl⟩), ?_⟩
  rintro good D ⟨i, n, sub⟩
  exact P.lower sub (good i n)

namespace Slow

variable (faith : Random.IsFaithful ν) (bool : ComplementedLattice B)
    (basis : Certification.HasBasis X)
    (task : ∀ D, D ∈ P ↔ ∀ k, ∃ n, D ≤ v k n)
    (mono : ∀ k, Monotone (v k))
    (rows : ∀ k, ⊤ ∈ saturate b (oneMember (v k)))
    (fails : ⊤ ∉ resolution b P)

include faith bool basis task mono rows fails in
theorem force :
    ∃ K, ∀ f : ℕ → ℕ, ∃ E ∈ P, E ≠ ⊥ ∧ ∀ V, b V ⊓ E ≠ ⊥ →
      ∀ g : ℕ → ℕ, (∀ᶠ k in atTop, b V ⊓ E ≤ v k (g k)) → Dominates f (read K g) := by
  have some_bad : ∃ D : B, D ≠ ⊥ ∧ ∀ V, b V ⊓ D ≠ ⊥ →
      ∃ k, ∀ n, ¬ b V ⊓ D ≤ v k n := by
    by_contra! all
    refine fails ⟨(task ⊥).mpr (fun _ => ⟨0, bot_le⟩), fun E _ ne => ?_⟩
    obtain ⟨V, hit, good⟩ := all E ne
    exact ⟨V, hit, (task _).mpr good⟩
  obtain ⟨D, nz, bad⟩ := some_bad
  obtain ⟨K, slow⟩ := pieces faith bool bad basis nz mono (fun k =>
    (taskNucleus b (oneMember (v k))).lower le_top (rows k))
  refine ⟨K, fun f => ?_⟩
  obtain ⟨E, _, live, good, h⟩ := slow f
  exact ⟨E, (task _).mpr good, live, fun V hit g tail =>
    (h V hit g tail).mono fun _ lt => lt.le⟩

include task mono in
theorem bound_menu {W : ℕ → B} (good : ∀ n, W n ∈ P) :
    ∃ g : ℕ → ℕ, ∀ n, ∀ᶠ k in atTop, W n ≤ v k (g k) := by
  choose f ok using fun n => (task (W n)).mp (good n)
  let g k := (Finset.range (k+1)).sup fun i => f i k
  refine ⟨g, fun n => eventually_atTop.mpr ⟨n, fun k le => ?_⟩⟩
  exact (ok n k).trans (mono _ (Finset.le_sup (f := fun i => f i k)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le le))))

omit [IsFiniteValuation ν] in
include faith task mono in
/-- There is a single menu covering every good event whose row
answers eventually obey g. The initial exceptions are absorbed by
one arbitrary finite increase of the whole schedule. -/
theorem maximal_menu (g : ℕ → ℕ) :
    ∃ W : ℕ → B, (∀ n, W n ∈ P) ∧
      ∀ E ∈ P, (∀ᶠ k in atTop, E ≤ v k (g k)) → ∃ n, E ≤ W n := by
  choose W ok maxW using fun n => greatest_of_σSup faith
    (fun A => ∀ k, A ≤ v k (max n (g k))) ⟨⊥, fun _ => bot_le⟩
    (fun _ h k => σSup_le _ _ (fun i => h i k))
  refine ⟨W, fun n => (task _).mpr fun k => ⟨_, ok n k⟩, ?_⟩
  intro E mem late
  obtain ⟨r, tail⟩ := eventually_atTop.mp late
  choose f le using (task E).mp mem
  let n := (Finset.range r).sup f
  refine ⟨n, maxW _ E fun k => ?_⟩
  rcases lt_or_ge k r with small | large
  · exact (le k).trans (mono _ ((Finset.le_sup (f := f)
      (Finset.mem_range.mpr small)).trans (le_max_left _ _)))
  exact (tail k large).trans (mono _ (le_max_right _ _))

include faith bool basis task mono rows fails in
theorem lower_bound {W : ι → ℕ → B} (good : pool W ≤ P)
    (covers : P ≤ resolution b (pool W)) : DominatingIndex ι := by
  obtain ⟨K, slow⟩ := force faith bool basis task mono rows fails
  choose g bound using fun i => bound_menu task mono (pool_le_iff.mp good i)
  refine ⟨fun i => read K (g i), fun f => ?_⟩
  obtain ⟨E, yes, ne, late⟩ := slow f
  obtain ⟨V, live, i, n, le⟩ := (covers yes).2 _ le_rfl ne
  exact ⟨i, late _ live _ ((bound i n).mono fun _ sub => le.trans sub)⟩

omit [IsFiniteValuation ν] in
include faith task mono in
theorem upper_bound (dom : DominatingIndex ι) : ∃ W : ι → ℕ → B, pool W = P := by
  obtain ⟨g, all⟩ := dom
  choose W ok covers using fun i => maximal_menu faith task mono (g i)
  refine ⟨W, le_antisymm (pool_le_iff.mpr ok) ?_⟩
  intro E good
  choose f le using (task E).mp good
  obtain ⟨i, h⟩ := all f
  exact ⟨i, covers i _ good (h.mono fun k late => (le k).trans (mono _ late))⟩

include faith bool basis task mono rows fails in
theorem size_iff :
    (∃ W : ι → ℕ → B, pool W ≤ P ∧ P ≤ resolution b (pool W)) ↔ DominatingIndex ι := by
  refine ⟨fun ⟨_, good, covers⟩ => lower_bound faith bool basis task mono rows fails good covers,
    fun dom => ?_⟩
  obtain ⟨W, eq⟩ := upper_bound faith task mono dom
  exact ⟨W, eq.le, eq.ge.trans (resolution b).le_apply⟩

abbrev Menu (P : LowerSet B) := {W : ℕ → B // ∀ n, W n ∈ P}

include faith bool basis task mono rows fails in
/-- Any comparison between ordinary containment of menus and
containment up to priority search has the same Tukey type. -/
theorem menu_order (R : Menu P → Menu P → Prop)
    (lo : ∀ V W, (∀ i, ∃ j, V.val i ≤ W.val j) → R V W)
    (hi : ∀ V W, R V W → ∀ i, V.val i ∈ resolution b (oneMember W.val)) :
    TukeyEquiv R Dominates := by
  obtain ⟨K, slow⟩ := force faith bool basis task mono rows fails
  choose E good nz need using slow
  choose g bound using fun W : Menu P => bound_menu task mono W.property
  choose U ok all using maximal_menu faith task mono
  constructor
  · refine ⟨g, fun h => ⟨U h, ok h⟩, fun W h le => lo _ _ fun i => all h _ (W.property i) ?_⟩
    exact ((bound W i).and le).mono fun k p => p.1.trans (mono k p.2)
  refine ⟨fun f => ⟨fun _ => E f, fun _ => good f⟩, fun W => read K (g W), fun f W h => ?_⟩
  obtain ⟨V, hit, n, le⟩ := (hi _ W h 0).2 (E f) le_rfl (nz f)
  exact need f V hit _ ((bound W n).mono fun _ sub => le.trans sub)

end Slow
end
end LocaleLean.Integration.EventTask
