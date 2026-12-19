/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.TraceObserver

/-! # Common coarsenings from deadline schedules

If every observer can decide each individual alarm, eventual domination
of their deadline schedules suffices for a single cheap solution below
them all. Every countable family has such a bound.
-/

open scoped ENNReal
namespace LocaleLean.Integration
open SigmaCompleteLattice SigmaValuation Conditioning
open SigmaSublocale (IsFitted)
noncomputable section
universe u v

namespace ReportFamily
variable {X : Type u} {B : Type v} [SigmaFrame X] [SigmaFrame B]
  {b : X →σ B} {S : Set B}

theorem decides_partial (s : ReportFamily b S) {D : ℕ → X}
    (dec : ∀ k, Decides b S (D k)) (n : ℕ) : Decides b S (partialSup D n) := by
  induction n with
  | zero =>
    exact ⟨_, s.old ⊤, by rw [partialSup_zero, SigmaFrameHom.map_bot,
      SigmaFrameHom.map_top]; exact isCompl_bot_top⟩
  | succ n ih =>
    obtain ⟨U, u, c⟩ := dec n
    obtain ⟨V, v, d⟩ := ih
    exact ⟨_, s.inf u v, by rw [partialSup_succ, SigmaFrameHom.map_sup]; exact c.sup_inf d⟩

/-- A union of decidable alarms is decidable if the alarms eventually
vanish on each member of an observable cover. -/
theorem complement_of_locally_finite (s : ReportFamily b S) {D : ℕ → X}
    (dec : ∀ k, Decides b S (D k)) {W : ℕ → B} (cover : σSup W = ⊤)
    (mem : ∀ i, W i ∈ S) (stop : ∀ i, ∃ m, ∀ k ≥ m, b (D k) ⊓ W i = ⊥)
    {C : B} (c : IsCompl (b (σSup D)) C) : C ∈ S := by
  rw [← inf_top_eq C, ← cover, SigmaFrame.inf_σSup_eq]
  apply s.join
  intro i
  obtain ⟨m, late⟩ := stop i
  obtain ⟨V, v, d⟩ := s.decides_partial dec m
  have eq : C ⊓ W i = V ⊓ W i := by
    refine le_antisymm (inf_le_inf_right _
      (d.Antitone c (b.monotone (partialSup_le_σSup D m)))) (le_inf ?_ inf_le_right)
    apply Disjoint.le_of_codisjoint _ c.codisjoint
    rw [disjoint_iff, inf_comm, SigmaFrameHom.map_σSup, SigmaFrame.σSup_inf_eq]
    apply bot_unique
    apply σSup_le
    intro k
    rw [← inf_assoc]
    rcases lt_or_ge k m with lt | ge
    · exact inf_le_left.trans
        ((inf_le_inf_right _ (b.monotone (le_partialSup D lt))).trans d.inf_eq_bot.le)
    rw [inf_right_comm]
    exact inf_le_left.trans (late k ge).le
  rw [eq]
  exact s.inf v (mem i)

end ReportFamily

namespace TailLaw
variable {X : Type u} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]
  (fit : IsFitted X) {A : ℕ → ℕ → X} (anti : ∀ k, Antitone (A k))
  {ι : Type v}

local notation "H" => Hull μ fit
local notation "J" => embed μ fit

/-- One schedule works eventually on every patch of a cover.
The index after which it works may depend on the patch. -/
def Admits (μ : SigmaValuation X) [IsFiniteValuation μ] (fit : IsFitted X)
    (A : ℕ → ℕ → X) (S : Set (Hull μ fit)) (g : ℕ → ℕ) : Prop :=
  ∃ W : ℕ → Hull μ fit, σSup W = ⊤ ∧ ∀ i, W i ∈ S ∧
    ∃ m, ∀ k ≥ m, embed μ fit (A k (g k)) ⊓ W i = ⊥

include fit anti in
/-- Every simultaneous bound on these schedules can be turned into
an integer display of arbitrarily small mean below all the observers. -/
theorem cheap_of_schedule {S : ι → Set H} (fam : ∀ i, ReportFamily J (S i))
    (dec : ∀ i k n, ReportFamily.Decides J (S i) (A k n))
    (null : μ.outerSub (exception A) = 0) {g : ℕ → ℕ}
    (bound : ∀ i, Admits μ fit A (S i) g) {ε : ℝ} (he : 0 < ε) :
    ∃ T, Cheap μ fit ε T ∧ Solves μ fit A T ∧ ∀ i, T ⊆ S i := by
  let P (U : X) := Off A U ∧ ∀ i, ReportFamily.Decides J (S i) U
  have meet (U V) (u : P U) (v : P V) : P (U ⊓ V) :=
    ⟨Off.inf anti u.1 v.1, fun i => (fam i).decides_inf (u.2 i) (v.2 i)⟩
  have small (δ : ℝ) (hd : 0 < δ) : ∃ U, (μ U).toReal < δ ∧ P U := by
    obtain ⟨E, cost, good⟩ := (null_iff_off fit anti).mp null δ hd
    choose n hn using good
    let D (k) := A k (max (n k) (g k))
    have le : σSup D ≤ E :=
      σSup_le _ _ fun k => (anti k (le_max_left _ _)).trans (hn k)
    refine ⟨_, (ENNReal.toReal_mono (μ.measure_ne_top _) (μ.mono le)).trans_lt cost,
      (fun k => ⟨_, le_σSup D k⟩), fun i => ?_⟩
    obtain ⟨W, cover, ok⟩ := bound i
    obtain ⟨C, c⟩ := complemented μ fit (σSup D)
    refine ⟨C, (fam i).complement_of_locally_finite (D := D)
      (fun k => dec i k _) cover (fun j => (ok j).1) ?_ c, c⟩
    intro j
    obtain ⟨m, hm⟩ := (ok j).2
    exact ⟨m, fun k h => bot_unique ((inf_le_inf_right _
      ((J).monotone (anti k (le_max_right _ _)))).trans (hm k h).le)⟩
  obtain ⟨D, a, mono, cost, cov, info⟩ := cheap_index fit meet small he
  let b := incl fit (decisions μ D)
  refine ⟨tests μ fit D Set.univ, ⟨D, a, rfl, mono, cost, fun i => (info i).2.1⟩,
    ⟨fun i => b (a (Set.Iic i)), by rw [← b.map_σSup, cov, b.map_top],
      fun i => ⟨(a (Set.Iic i)).property, ?_⟩⟩,
    fun i => tests_le_of_decides fit (fam i) (fun j _ => (info j).1.2 i)⟩
  apply (info i).1.1.on (U := D i)
  exact (map_compl_pair b (info i).2.2).inf_eq_bot

include fit anti in
/-- Diagonalize the deadlines across both observers and their patches. -/
theorem countable_schedule {S : ℕ → Set H} (solve : ∀ i, Solves μ fit A (S i)) :
    ∃ g, ∀ i, Admits μ fit A (S i) g := by
  choose W cover good using solve
  choose n hn using fun i j k => (good i j).2 k
  let g (k : ℕ) := (Finset.range (k+1)).sup fun p => n p.unpair.1 p.unpair.2 k
  refine ⟨g, fun i => ⟨W i, cover i, fun j => ⟨(good i j).1, Nat.pair i j, ?_⟩⟩⟩
  intro k h
  have le : n i j k ≤ g k := by
    simpa only [Nat.unpair_pair] using (Finset.le_sup
      (f := fun p : ℕ => n p.unpair.1 p.unpair.2 k)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))
  exact bot_unique ((inf_le_inf_right _ ((J).monotone (anti k le))).trans (hn i j k).le)

include fit anti in
/-- Countably many solutions have a common solving coarsening if
each of them decides the separate alarms. -/
theorem cheap_below {S : ℕ → Set H} (fam : ∀ i, ReportFamily J (S i))
    (dec : ∀ i k n, ReportFamily.Decides J (S i) (A k n))
    (solve : ∀ i, Solves μ fit A (S i)) {ε : ℝ} (he : 0 < ε) :
    ∃ T, Cheap μ fit ε T ∧ Solves μ fit A T ∧ ∀ i, T ⊆ S i := by
  obtain ⟨g, bound⟩ := countable_schedule fit anti solve
  exact cheap_of_schedule fit anti fam dec (Solves.null fit (solve 0)) bound he

variable (cl : ∀ k n, IsComplemented (A k n))

include fit anti cl in
/-- For clopen alarms no additional decision hypothesis is needed.
The common display represents a fitted refinement even if the input
families of reports do not. -/
theorem clopen_below {S : ℕ → Set H} (fam : ∀ i, ReportFamily J (S i))
    (solve : ∀ i, Solves μ fit A (S i)) {ε : ℝ} (he : 0 < ε) :
    ∃ T, Cheap μ fit ε T ∧ Solves μ fit A T ∧ ∀ i, T ⊆ S i := by
  refine cheap_below fit anti fam ?_ solve he
  intro i k n
  obtain ⟨V, c⟩ := cl k n
  exact ⟨_, (fam i).old V, map_compl_pair J c⟩

include fit anti cl in
/-- Inside any solution one can simultaneously omit countably
many reports that are individually unforced. -/
theorem clopen_avoid_list {S : Set H} (s : ReportFamily J S) (solve : Solves μ fit A S)
    {F : ℕ → H} (free : ∀ n, ¬ TraceOpen μ fit A (F n)) {ε : ℝ} (he : 0 < ε) :
    ∃ T, Cheap μ fit ε T ∧ Solves μ fit A T ∧ T ⊆ S ∧ ∀ n, F n ∉ T := by
  have avoid (n) : ∃ T, Cheap μ fit ε T ∧ Solves μ fit A T ∧ F n ∉ T := by
    have no := mt (traceOpen_iff fit anti (Solves.null fit solve) (F n) he).mpr (free n)
    push Not at no
    exact no
  choose V cheap ok miss using avoid
  let R : ℕ → Set H
    | 0 => S
    | n+1 => V n
  have fam (i) : ReportFamily J (R i) := by
    cases i with
    | zero => exact s
    | succ n => exact (Cheap.refinement fit (cheap n)).family fit
  have good (i) : Solves μ fit A (R i) := by
    cases i with
    | zero => exact solve
    | succ n => exact ok n
  obtain ⟨T, cost, solves, sub⟩ := clopen_below fit anti cl fam good he
  exact ⟨T, cost, solves, sub 0, fun n h => miss n (sub (n+1) h)⟩

include fit anti cl in
/-- Any minimal fitted solution for clopen alarms is the least one. -/
theorem minimal_isLeast {S : Set H}
    (min : Minimal (fun T => Refinement μ fit T ∧ Solves μ fit A T) S) :
    IsLeast {T | Refinement μ fit T ∧ Solves μ fit A T} S := by
  refine ⟨min.1, ?_⟩
  intro T ht F f
  by_contra out
  have free : ¬ TraceOpen μ fit A F :=
    fun h => out (Refinement.contains_trace fit ht.1 ht.2 h)
  obtain ⟨R, cost, good, sub, miss⟩ := clopen_avoid_list fit anti cl
    (min.1.1.family fit) min.1.2 (F := fun _ => F) (fun _ => free)
    (show (0 : ℝ) < 1 by norm_num)
  exact miss 0 (min.2 ⟨Cheap.refinement fit cost, good⟩ sub f)

end TailLaw
end
end LocaleLean.Integration
