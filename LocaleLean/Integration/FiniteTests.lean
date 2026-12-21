/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.ContinuousLimit
import LocaleLean.Integration.LocalCompactness
import LocaleLean.Integration.ClopenLimits

/-! # The order of finite tests inside a fixed observer

A generating filtration supplies a countable Boolean basis, the
tests decided at some finite time. The same opens can be generated
by several different such algebras.
-/

namespace LocaleLean.Integration
open SigmaValuation SigmaCompleteLattice Certification
noncomputable section
universe u
variable {X : Type u} [SigmaFrame X] {μ : SigmaValuation X}

namespace Observation
variable {P Q : Observation μ} {U V : X}

/-- A finite observation on a patch decides U there if each relative
cell is either inside U or disjoint from U. -/
def DecidesOn (P : Observation μ) (V U : X) : Prop :=
  ∀ i, P.cell i ⊓ V ≤ U ∨ Disjoint (P.cell i ⊓ V) U

theorem Decides.inf (u : P.Decides U) (v : P.Decides V) : P.Decides (U ⊓ V) := by
  intro i
  rcases u i with l | d
  · exact (v i).imp (le_inf l) (fun h => h.mono_right inf_le_right)
  exact .inr (d.mono_right inf_le_left)

theorem Decides.opposite (u : P.Decides U) (c : IsCompl U V) : P.Decides V := by
  intro i
  rcases u i with l | d
  · exact .inr (c.disjoint.mono_left l)
  exact .inl (c.le_right_iff.mpr d)

theorem refines_iff_decides_cells :
    P.Refines Q ↔ ∀ i, P.Decides (Q.cell i) := by
  refine ⟨fun h => h.decides, fun h i => ?_⟩
  by_contra! miss
  have bot : P.cell i = ⊥ := by
    rw [← inf_top_eq (P.cell i), ← Q.cover, Finset.sup_inf_distrib_left]
    exact bot_unique (Finset.sup_le fun j _ => ((h j i).resolve_left (miss j)).le_bot)
  exact P.positive i (by rw [bot, μ.map_bot])

theorem DecidesOn.mono (h : P.DecidesOn V U) (r : Q.Refines P) : Q.DecidesOn V U := by
  intro i
  obtain ⟨j, sub⟩ := r i
  have le := inf_le_inf_right V sub
  exact (h j).imp (le.trans ·) (fun d => d.mono_left le)

theorem decides_union (P : Observation μ) (A : Finset P.Index) :
    P.Decides (A.sup P.cell) := by
  classical
  induction A using Finset.induction_on with
  | empty => exact fun _ => .inr (by simp)
  | insert i A fresh ih =>
    rw [Finset.sup_insert]
    exact (P.self_refines.decides i).sup ih

theorem DecidesOn.finite_trace (h : P.DecidesOn V U) :
    ∃ A : Finset P.Index, A.sup P.cell ⊓ V = U ⊓ V := by
  classical
  refine ⟨Finset.univ.filter (fun i => P.cell i ⊓ V ≤ U), le_antisymm ?_ ?_⟩
  · rw [Finset.sup_inf_distrib_right]
    exact Finset.sup_le fun _ mem => le_inf (Finset.mem_filter.mp mem).2 inf_le_right
  conv_lhs => rw [← top_inf_eq (U ⊓ V), ← P.cover, Finset.sup_inf_distrib_right]
  apply Finset.sup_le
  intro i _
  rw [← inf_assoc, inf_right_comm]
  rcases h i with sub | miss
  · exact inf_le_left.trans
      (inf_le_inf_right V (Finset.le_sup (f := P.cell) (Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, sub⟩)))
  exact miss.le_bot.trans bot_le

theorem Decides.finite (h : P.Decides U) : ∃ A : Finset P.Index, A.sup P.cell = U := by
  have all : P.DecidesOn ⊤ U := by simpa [DecidesOn, Decides] using h
  simpa using all.finite_trace

end Observation

namespace ObservationFiltration
variable {F G L : ObservationFiltration μ} {U V : X}

def FiniteTest (F : ObservationFiltration μ) (U : X) : Prop :=
  ∃ n, (F.atTime n).Decides U

def FiniteOn (F : ObservationFiltration μ) (V U : X) : Prop :=
  ∃ n, (F.atTime n).DecidesOn V U

/-- Inclusion of the finite-time information. No bound on the
delay in going from one presentation to the other is prescribed. -/
def Subordinate (F G : ObservationFiltration μ) : Prop :=
  ∀ n, ∃ m, (G.atTime m).Refines (F.atTime n)

theorem subordinate_iff :
    F.Subordinate G ↔ ∀ U, F.FiniteTest U → G.FiniteTest U := by
  constructor
  · rintro h U ⟨n, ok⟩
    obtain ⟨m, r⟩ := h n
    exact ⟨m, ok.mono r⟩
  intro h n
  choose m hm using fun i => h _ ⟨n, (F.atTime n).self_refines.decides i⟩
  obtain ⟨k, above⟩ := Finite.exists_le m
  exact ⟨k, Observation.refines_iff_decides_cells.mpr fun i => (hm i).mono (G.refine (above i))⟩

theorem Subordinate.refl (F : ObservationFiltration μ) : F.Subordinate F :=
  fun n => ⟨n, (F.atTime n).self_refines⟩

theorem Subordinate.trans (a : F.Subordinate G) (b : G.Subordinate L) : F.Subordinate L :=
  subordinate_iff.mpr fun U h => subordinate_iff.mp b U (subordinate_iff.mp a U h)

theorem Subordinate.generates (a : F.Subordinate G) (gen : F.Generates) : G.Generates := by
  intro U
  obtain ⟨A, eq, ok⟩ := gen U
  exact ⟨A, eq, fun i => subordinate_iff.mp a _ (ok i)⟩

theorem finiteOn_iff : F.FiniteOn V U ↔ ∃ W, F.FiniteTest W ∧ W ⊓ V = U ⊓ V := by
  constructor
  · rintro ⟨n, ok⟩
    obtain ⟨A, eq⟩ := ok.finite_trace
    exact ⟨_, ⟨n, (F.atTime n).decides_union A⟩, eq⟩
  rintro ⟨W, ⟨n, ok⟩, eq⟩
  refine ⟨n, fun i => ?_⟩
  rcases ok i with yes | no
  · exact .inl ((inf_le_inf_right V yes).trans (eq.le.trans inf_le_left))
  right
  rw [disjoint_iff, inf_assoc, inf_comm V, ← eq, ← inf_assoc, no.eq_bot, bot_inf_eq]

theorem FiniteTest.complemented (h : F.FiniteTest U) : IsComplemented U := by
  obtain ⟨_, dec⟩ := h
  exact dec.isComplemented

theorem FiniteTest.sup (a : F.FiniteTest U) (b : F.FiniteTest V) : F.FiniteTest (U ⊔ V) := by
  obtain ⟨m, p⟩ := a
  obtain ⟨n, q⟩ := b
  exact ⟨max m n, (p.mono (F.refine (le_max_left _ _))).sup (q.mono (F.refine (le_max_right _ _)))⟩

theorem FiniteTest.inf (a : F.FiniteTest U) (b : F.FiniteTest V) : F.FiniteTest (U ⊓ V) := by
  obtain ⟨m, p⟩ := a
  obtain ⟨n, q⟩ := b
  exact ⟨max m n, (p.mono (F.refine (le_max_left _ _))).inf (q.mono (F.refine (le_max_right _ _)))⟩

theorem FiniteTest.opposite (a : F.FiniteTest U) (c : IsCompl U V) : F.FiniteTest V := by
  obtain ⟨n, p⟩ := a
  exact ⟨n, p.opposite c⟩

theorem finite_top (F : ObservationFiltration μ) : F.FiniteTest ⊤ :=
  ⟨0, fun _ => .inl le_top⟩

theorem finite_bot (F : ObservationFiltration μ) : F.FiniteTest ⊥ :=
  ⟨0, fun _ => .inr disjoint_bot_right⟩

theorem enumerate (F : ObservationFiltration μ) :
    ∃ D : ℕ → X, (∀ n, F.FiniteTest (D n)) ∧ ∀ U, F.FiniteTest U → ∃ n, D n = U := by
  classical
  let J := Σ n, Finset (F.atTime n).Index
  have : Nonempty J := ⟨⟨0, ∅⟩⟩
  obtain ⟨e, onto⟩ := exists_surjective_nat J
  refine ⟨fun n => (e n).2.sup (F.atTime (e n).1).cell,
    fun n => ⟨_, (F.atTime _).decides_union _⟩, ?_⟩
  rintro U ⟨n, d⟩
  obtain ⟨A, h⟩ := d.finite
  obtain ⟨i, hi⟩ := onto ⟨n, A⟩
  exact ⟨i, by dsimp only; rw [hi]; exact h⟩

theorem Generates.basis (gen : F.Generates) : HasBasis X := by
  obtain ⟨D, _, all⟩ := F.enumerate
  refine ⟨D, fun U V bad => ?_⟩
  obtain ⟨A, rfl, tests⟩ := gen U
  rw [σSup_le_iff] at bad
  obtain ⟨j, miss⟩ := not_forall.mp bad
  obtain ⟨i, eq⟩ := all _ (tests j)
  exact ⟨i, eq.le.trans (le_σSup A j), fun h => miss (eq.ge.trans h)⟩

theorem Generates.regular (gen : F.Generates) : IsRegularσFrame X := by
  constructor
  intro U
  obtain ⟨V, rfl, ok⟩ := gen U
  refine ⟨V, fun i => ?_, rfl⟩
  obtain ⟨K, c⟩ := (show F.FiniteTest (V i) from ok i).complemented
  exact ⟨K, c.inf_eq_bot, top_unique (c.sup_eq_top.ge.trans (sup_le_sup_right (le_σSup V i) _))⟩

end ObservationFiltration
end
end LocaleLean.Integration
