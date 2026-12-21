/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.UniformPrice
import LocaleLean.Integration.ExactLaws

/-! # Detecting the way-below relation by clopen tests

On V way below the top, a generating filtration decides each
clopen by a finite stage. Otherwise one old discrete integer takes
every value on V. Its clopen cuts cannot all be traced there by any
countable list of reports.
-/

namespace LocaleLean.Integration.ObservationFiltration
open SigmaValuation SigmaCompleteLattice Certification
noncomputable section
universe u
variable {X : Type u} [SigmaFrame X] {μ : SigmaValuation X}
  {F : ObservationFiltration μ} {V : X}

/-- A clopen cover with no finite subcover on V gives a discrete
label whose every value occurs on V. -/
theorem unbounded_on (C : ℕ → Clopen X) (cov : σSup (fun i => (C i).elt) = ⊤)
    (unb : ∀ n, ¬ V ≤ partialSup (fun i => (C i).elt) n) :
    ∃ a : Set ℕ →σ X, ∀ n : ℕ, a {n} ⊓ V ≠ ⊥ := by
  let b := Search.firstAnswer C cov
  have hit (N : ℕ) : ∃ i > N, b {i} ⊓ V ≠ ⊥ := by
    by_contra! bad
    apply unb (N+1)
    conv_lhs => rw [← top_inf_eq V, ← Search.first_cover C cov, SigmaFrame.σSup_inf_eq]
    apply σSup_le
    intro i
    rcases le_or_gt i N with le | late
    · exact inf_le_left.trans (inf_le_left.trans
        (le_partialSup (fun j => (C j).elt) (Nat.lt_succ_of_le le)))
    have z := bad i late
    unfold b at z
    rw [Search.firstAnswer_eq] at z
    exact z.le.trans bot_le
  obtain ⟨φ, strict, good⟩ := Nat.exists_strictMono_subsequence hit
  let k : Set ℕ →σ Set ℕ := {
    toFun S := Function.invFun φ ⁻¹' S
    map_inf' _ _ := rfl
    map_top' := rfl
    map_bot' := rfl
    map_σSup' W := Set.preimage_iUnion }
  refine ⟨b.comp k, fun n z => good n (bot_unique ?_)⟩
  have le : ({φ n} : Set ℕ) ≤ k {n} :=
    Set.singleton_subset_iff.mpr (Function.leftInverse_invFun strict.injective n)
  exact (inf_le_inf_right _ (b.monotone le)).trans z.le

theorem Generates.unbounded_label (g : F.Generates) (bad : ¬ WayBelow V ⊤) :
    ∃ a : Set ℕ →σ X, ∀ n : ℕ, a {n} ⊓ V ≠ ⊥ := by
  let _ := g.basis.subcover
  rw [wayBelow_iff] at bad
  unfold Supports at bad
  push Not at bad
  obtain ⟨U, mono, cov, missed⟩ := bad
  obtain ⟨W, full, sub⟩ := g.finite_cover (top_unique cov)
  choose K c using fun i => (sub i).1.complemented
  let C (i) : Clopen X := ⟨W i, K i, c i⟩
  have bound (n) : ∃ j, partialSup W n ≤ U j := by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨i, le⟩ := ih
      obtain ⟨j, w⟩ := (sub n).2
      rw [partialSup_succ]
      exact ⟨max i j, sup_le (w.trans (mono (le_max_right i j)))
        (le.trans (mono (le_max_left i j)))⟩
  refine unbounded_on C full fun n le => ?_
  obtain ⟨i, sub⟩ := bound n
  exact missed i (le.trans sub)

/-- A countable collection of old traces cannot exhaust the
clopens on a patch carrying every value of a discrete integer. -/
theorem diagonal_clopen (a : Set ℕ →σ X) (hit : ∀ n : ℕ, a {n} ⊓ V ≠ ⊥)
    (T : ℕ → X) : ∃ C : Clopen X, ∀ n, T n ⊓ V ≠ C.elt ⊓ V := by
  let S := {n : ℕ | ¬ a {n} ⊓ V ≤ T n}
  have c : IsCompl (a S) (a Sᶜ) := IsCompl.of_eq
    (by rw [← a.map_inf, inf_compl_eq_bot, a.map_bot])
    (by rw [← a.map_sup, sup_compl_eq_top, a.map_top])
  refine ⟨⟨_, _, c⟩, fun n eq => ?_⟩
  change T n ⊓ V = a S ⊓ V at eq
  by_cases h : n ∈ S
  · exact h ((inf_le_inf_right V (a.monotone (Set.singleton_subset_iff.mpr h))).trans
      (eq.ge.trans inf_le_left))
  have le : a {n} ⊓ V ≤ T n := by_contra fun ne => h ne
  have left := (le_inf le (show a {n} ⊓ V ≤ V from inf_le_right)).trans (eq.le.trans inf_le_left)
  have right : a {n} ⊓ V ≤ a Sᶜ := inf_le_left.trans
    (a.monotone (Set.singleton_subset_iff.mpr h))
  exact hit n (bot_unique ((le_inf left right).trans c.inf_eq_bot.le))

/-- Compactness relative to the whole observer can be tested
solely with binary questions that already have continuous answers. -/
theorem Generates.wayBelow_iff_finite (g : F.Generates) :
    WayBelow V ⊤ ↔ ∀ D : Clopen X, F.FiniteOn V D.elt := by
  let _ := g.basis.subcover
  constructor
  · intro compact D
    obtain ⟨A, ma, ea, da⟩ := (g D.elt).approx
    obtain ⟨B, mb, eb, _⟩ := (g D.compl).approx
    have cov : ⊤ ≤ σSup (fun n => A n ⊔ B n) := by
      rw [← D.isCompl'.sup_eq_top, ← ea, ← eb]
      exact sup_le (σSup_le_σSup fun _ => le_sup_left) (σSup_le_σSup fun _ => le_sup_right)
    obtain ⟨i, sub⟩ := wayBelow_iff.mp compact _ (fun _ _ le => sup_le_sup (ma le) (mb le)) cov
    refine finiteOn_iff.mpr ⟨A i, da i, le_antisymm
      (inf_le_inf_right V ((le_σSup A i).trans ea.le)) (le_inf ?_ inf_le_right)⟩
    exact Disjoint.left_le_of_le_sup_right (inf_le_right.trans sub)
      (D.isCompl'.disjoint.mono inf_le_left ((le_σSup B i).trans eb.le))
  intro all
  by_contra bad
  obtain ⟨a, hit⟩ := g.unbounded_label bad
  obtain ⟨T, _, enum⟩ := F.enumerate
  obtain ⟨D, miss⟩ := diagonal_clopen a hit T
  obtain ⟨U, test, eq⟩ := finiteOn_iff.mp (all D)
  obtain ⟨n, rfl⟩ := enum U test
  exact miss n eq

/-- The characterization does not depend on the chosen generating
filtration. Equivalently the old clopen tests have only countably
many distinct restrictions to V. -/
theorem Generates.wayBelow_iff_countable (g : F.Generates) :
    WayBelow V ⊤ ↔ ∃ T : ℕ → X, ∀ D : Clopen X, ∃ n, T n ⊓ V = D.elt ⊓ V := by
  constructor
  · intro compact
    obtain ⟨T, _, enum⟩ := F.enumerate
    refine ⟨T, fun D => ?_⟩
    obtain ⟨U, test, eq⟩ := finiteOn_iff.mp (g.wayBelow_iff_finite.mp compact D)
    obtain ⟨n, rfl⟩ := enum U test
    exact ⟨n, eq⟩
  rintro ⟨T, all⟩
  by_contra bad
  obtain ⟨a, hit⟩ := g.unbounded_label bad
  obtain ⟨D, miss⟩ := diagonal_clopen a hit T
  obtain ⟨n, eq⟩ := all D
  exact miss n eq

/-- One countable family of old clopens works simultaneously for
all finite-time reports of this filtration. -/
theorem Generates.compact_tests (g : F.Generates) :
    ∃ D : ℕ → Clopen X, ∀ V, F.FiniteTest V →
      (WayBelow V ⊤ ↔ ∀ i, F.FiniteOn V (D i).elt) := by
  obtain ⟨V, _, enum⟩ := F.enumerate
  have bad (n) : ∃ D : Clopen X, F.FiniteOn (V n) D.elt → WayBelow (V n) ⊤ := by
    by_cases h : WayBelow (V n) ⊤
    · exact ⟨⊥, fun _ => h⟩
    obtain ⟨D, miss⟩ := not_forall.mp (mt g.wayBelow_iff_finite.mpr h)
    exact ⟨D, fun good => (miss good).elim⟩
  choose D force using bad
  refine ⟨D, fun W test => ⟨fun compact i => g.wayBelow_iff_finite.mp compact _, fun all => ?_⟩⟩
  obtain ⟨i, rfl⟩ := enum _ test
  exact force i (all i)

end
end LocaleLean.Integration.ObservationFiltration
