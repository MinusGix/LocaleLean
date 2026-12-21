/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.TaskLocale
import LocaleLean.Integration.PriorityList

/-! # What is forced by arbitrarily many separate decisions?

An event passes the test for a cover if each nonempty subevent has
a nonempty relatively old-open part contained in a finite subunion.
This is exactly what the join of the separate binary requests forces
about the task of reporting one successful index.
-/

open SigmaCompleteLattice
noncomputable section
universe u

namespace Nucleus
variable {L : Type*} [Order.Frame L] {x : L}

/-- Joins impose all the constituent fixed-point conditions. -/
theorem sSup_fixed {A : Set (Nucleus L)} (h : ∀ n ∈ A, n x ≤ x) : sSup A x ≤ x := by
  let S : Sublocale L := {
    carrier := {y | ∀ n ∈ A, y ∈ n.toSublocale}
    sInf_mem' T all n a := n.toSublocale.sInf_mem fun _ m => all m n a
    himp_mem' _ _ y n a := n.toSublocale.himp_mem (y n a) }
  have le : sSup A ≤ S.toNucleus := by
    apply sSup_le
    intro n a
    rw [← range_subset_range, Sublocale.range_toNucleus]
    exact fun _ y => y n a
  have mem : x ∈ S := fun n a => ⟨x, le_antisymm (h n a) n.le_apply⟩
  exact (le x).trans (by rw [Sublocale.toNucleus_apply, S.restrict_of_mem mem])

theorem sup_fixed {m n : Nucleus L} (a : m x ≤ x) (b : n x ≤ x) : (m ⊔ n) x ≤ x := by
  rw [← sSup_pair]
  apply sSup_fixed
  rintro k (rfl | (rfl : k = n))
  · exact a
  exact b

theorem iSup_fixed {ι : Type*} {n : ι → Nucleus L} (h : ∀ i, n i x ≤ x) :
    (⨆ i, n i) x ≤ x := by
  apply sSup_fixed
  rintro _ ⟨i, rfl⟩
  exact h i

end Nucleus

namespace LocaleLean.Integration.EventTask
open SigmaValuation Conditioning
variable {X B : Type u} [SigmaFrame X] [SigmaFrame B] (b : X →σ B)

/-- On each nonempty subevent, some nonempty relatively open part
supports an answer. This property may allow different first tests
on different subevents. -/
def resolvable (P : LowerSet B) : LowerSet B where
  carrier := {D | ⊥ ∈ P ∧ ∀ E ≤ D, E ≠ ⊥ → ∃ V, b V ⊓ E ≠ ⊥ ∧ b V ⊓ E ∈ P}
  lower' := fun _ _ le h => ⟨h.1, fun E sub => h.2 E (sub.trans le)⟩

theorem le_resolvable (P : LowerSet B) : P ≤ resolvable b P := by
  intro D good
  refine ⟨P.lower bot_le good, fun E sub ne => ?_⟩
  exact ⟨⊤, by rwa [b.map_top, top_inf_eq], P.lower (inf_le_right.trans sub) good⟩

theorem resolvable_mono : Monotone (resolvable b) := by
  intro P Q le D ok
  refine ⟨le ok.1, fun E sub ne => ?_⟩
  obtain ⟨V, hit, good⟩ := ok.2 E sub ne
  exact ⟨V, hit, le good⟩

/-- An enlargement of the old task nucleus, allowing repeated
restriction to a nonzero part of any given event. -/
def resolution : Nucleus (LowerSet B) where
  toFun := resolvable b
  le_apply' := le_resolvable b
  idempotent' P := by
    intro D ok
    refine ⟨ok.1.1, fun E sub ne => ?_⟩
    obtain ⟨U, hit, h⟩ := ok.2 E sub ne
    obtain ⟨V, good⟩ := h.2 _ le_rfl hit
    exact ⟨V ⊓ U, by rw [b.map_inf, inf_assoc]; exact good⟩
  map_inf' P Q := by
    refine le_antisymm (le_inf (resolvable_mono b inf_le_left)
      (resolvable_mono b inf_le_right)) ?_
    rintro D ⟨p, q⟩
    refine ⟨⟨p.1, q.1⟩, fun E sub ne => ?_⟩
    obtain ⟨U, hit, h⟩ := p.2 E sub ne
    obtain ⟨V, nz, k⟩ := q.2 _ (inf_le_right.trans sub) hit
    refine ⟨V ⊓ U, ?_⟩
    rw [b.map_inf, inf_assoc]
    exact ⟨nz, P.lower inf_le_right h, k⟩

theorem task_le_resolution : taskNucleus b ≤ resolution b := by
  rintro P D ⟨U, cov, ok⟩
  refine ⟨P.lower bot_le (ok 0), fun E sub ne => ?_⟩
  have hit : ∃ i, b (U i) ⊓ E ≠ ⊥ := by
    by_contra! all
    apply ne
    calc E = b (σSup U) ⊓ E := (inf_eq_right.mpr (sub.trans cov)).symm
         _ = ⊥ := by rw [b.map_σSup, SigmaFrame.σSup_inf_eq, funext all, σSup_const]
  obtain ⟨i, nz⟩ := hit
  exact ⟨U i, nz, P.lower (inf_le_inf_left _ sub) (ok i)⟩

/-- A binary decision. Its validity is specified without a chosen
complement operation. -/
def decideEvent (A : B) : LowerSet B :=
  ⟨{F | SimpleExtension.Pure A F}, fun _ _ le h => SimpleExtension.Pure.mono h le⟩

theorem resolution_decide (A : B) :
    resolution b (decideEvent A) = ⊤ ↔ SimpleExtension.Resolvable b A := by
  rw [eq_top_iff]
  refine ⟨fun h E ne => (h (show E ∈ (⊤ : LowerSet B) from trivial)).2 E le_rfl ne, ?_⟩
  exact fun h _ _ => ⟨.inl bot_le, fun E _ ne => h E ne⟩

theorem solve_split {n : Nucleus (LowerSet B)} {A K : B} (c : IsCompl A K)
    (split : n (decideEvent A) = ⊤) {P : LowerSet B} {D : B}
    (yes : D ⊓ A ∈ n P) (no : D ⊓ K ∈ n P) : D ∈ n P := by
  let L : LowerSet B := ⟨Set.Iic D, IsLowerSet.Iic D⟩
  have le : L ⊓ decideEvent A ≤ n P := by
    rintro W ⟨sub, h | h⟩
    · exact (n P).lower (le_inf sub h) yes
    exact (n P).lower (le_inf sub (c.disjoint_left_iff.mp h)) no
  have ne := n.monotone le
  rw [n.map_inf, split, inf_top_eq, n.idempotent] at ne
  exact ne (n.le_apply (show D ∈ L from le_rfl))

/-- The greatest part of D covered by old tests on which n already
gives the desired answer. -/
theorem old_part {ν : SigmaValuation B} (faith : Random.IsFaithful ν)
    {n : Nucleus (LowerSet B)} (old : taskNucleus b ≤ n) {P : LowerSet B}
    (bot : ⊥ ∈ P) (D : B) :
    ∃ U, b U ⊓ D ∈ n P ∧ ∀ V, b V ⊓ D ∈ n P → b V ≤ b U := by
  let T := {A | ∃ U, b U = A ∧ A ⊓ D ∈ n P}
  have ne : ∃ A, A ∈ T := ⟨⊥, ⊥, b.map_bot, by rw [bot_inf_eq]; exact n.le_apply bot⟩
  have close (f : ℕ → B) (ok : ∀ i, f i ∈ T) : σSup f ∈ T := by
    choose U e good using ok
    have eq : b (σSup U) = σSup f := by rw [b.map_σSup, funext e]
    refine ⟨_, eq, ?_⟩
    have m : σSup f ⊓ D ∈ taskNucleus b (n P) := by
      refine ⟨U, inf_le_left.trans eq.ge, fun i => ?_⟩
      rw [e i, ← inf_assoc, inf_eq_left.mpr (le_σSup f i)]
      exact good i
    exact show _ ∈ n P from (show n (n P) ≤ n P from (n.idempotent _).le) (old _ m)
  obtain ⟨_, ⟨U, rfl, good⟩, max⟩ := greatest_of_σSup faith (· ∈ T) ne close
  exact ⟨U, good, fun V v => max _ ⟨V, rfl, v⟩⟩

variable {ν : SigmaValuation B} (faith : Random.IsFaithful ν) (bool : ComplementedLattice B)

include faith bool in
/-- To pass from separate successes to all of D, it suffices to
absorb one good additional piece beyond any old open. -/
theorem resolution_le_of_step {n : Nucleus (LowerSet B)} (old : taskNucleus b ≤ n)
    {P Q : LowerSet B} (zero : ⊥ ∈ P)
    (step : ∀ U K, IsCompl (b U) K → ∀ W, W ⊓ b U ∈ n P → W ⊓ K ∈ Q → W ∈ n P) :
    resolution b Q ≤ n P := by
  intro D ok
  obtain ⟨U, good, max⟩ := old_part b faith old zero D
  obtain ⟨K, comp⟩ := bool.exists_isCompl (b U)
  by_cases ne : D ⊓ K = ⊥
  · exact (n P).lower (le_inf (comp.symm.disjoint_left_iff.mp (disjoint_iff.mpr ne))
      le_rfl) good
  obtain ⟨V, hit, part⟩ := ok.2 _ inf_le_left ne
  have le := max V (step U K comp _
    ((n P).lower (le_inf inf_le_right (inf_le_left.trans inf_le_right)) good)
    (by rw [inf_assoc]; exact part))
  exact (hit (bot_unique (le_trans (inf_le_inf_right _ le)
    (le_trans (inf_le_inf_left _ inf_le_right) comp.inf_eq_bot.le)))).elim

include faith bool in
theorem resolution_eq :
    resolution b = taskNucleus b ⊔ ⨆ U, Nucleus.open (decideEvent (b U)) := by
  let n := taskNucleus b ⊔ ⨆ U, Nucleus.open (decideEvent (b U))
  refine le_antisymm (fun P => ?_) (sup_le (task_le_resolution b) (iSup_le fun U =>
    Nucleus.open_le_iff.mpr ((resolution_decide b _).mpr
      (SimpleExtension.Resolvable.old b U))))
  by_cases zero : ⊥ ∈ P
  · refine resolution_le_of_step b faith bool (n := n) le_sup_left zero ?_
    intro U K comp W yes no
    have le : Nucleus.open (decideEvent (b U)) ≤ n :=
      (le_iSup (fun V => Nucleus.open (decideEvent (b V))) U).trans le_sup_right
    exact solve_split comp (Nucleus.open_le_iff.mp le) yes (n.le_apply no)
  exact fun _ h => (zero h.1).elim

end LocaleLean.Integration.EventTask
end
