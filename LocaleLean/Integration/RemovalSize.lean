/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.CheapAnswers
import LocaleLean.Integration.MenuSize

/-! # How many successful observers witness exactly the forced removals?

For feasible tasks with cofinal closed answers three index problems
coincide. Intersect Gδ sublocales to obtain the obstruction inside Ran.
Exhaust the task by countable menus up to priority search. Or choose
sufficient observers with exactly the forced removals in common.
-/

namespace SigmaSublocale
variable {X : Type*} [SigmaFrame X] {Y Z : SigmaSublocale X}

theorem IsGDelta.inf (a : IsGDelta Y) (c : IsGDelta Z) : IsGDelta (Y ⊓ Z) := by
  let f : ℕ → SigmaSublocale X := fun n => if n = 0 then Y else Z
  have eq : Y ⊓ Z = SigmaSublocale.iInf f := by
    refine le_antisymm (le_iInf _ _ fun n => ?_)
      (le_inf (SigmaSublocale.iInf_le f 0) (SigmaSublocale.iInf_le f 1))
    dsimp [f]
    split
    · exact inf_le_left
    exact inf_le_right
  rw [eq]
  apply IsGDelta.iInf
  intro i
  dsimp [f]
  split <;> assumption

end SigmaSublocale

open scoped ENNReal
namespace LocaleLean.Integration.EventTask
open SigmaCompleteLattice SigmaValuation Conditioning TailLaw ReportFamily
open SigmaSublocale (IsFitted IsGDelta openSub)
noncomputable section
universe u w
variable {X : Type u} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]
    {fit : IsFitted X} {P : LowerSet (Hull μ fit)} {ι : Type w}
local notation "H" => Hull μ fit
local notation "J" => embed μ fit
local notation "M" => mass μ fit
local notation "R" => Random.ran μ
local notation "O" => obstruction J P ⊤

/-- Express Z as an intersection of Gδ sublocales relative to Ran. -/
def GDeltaIndex (μ : SigmaValuation X) (Z : SigmaSublocale X) (ι : Type w) : Prop :=
  ∃ G : ι → SigmaSublocale X, (∀ i, IsGDelta (G i)) ∧ (⨅ i, G i) ⊓ Random.ran μ = Z

/-- The family has precisely the forced removals in common. -/
def TestsRemoval (μ : SigmaValuation X) [IsFiniteValuation μ] (fit : IsFitted X)
    (P : LowerSet (Hull μ fit)) (S : ι → Set (Hull μ fit)) : Prop :=
  ∀ Z, (∀ i, Removes (embed μ fit) Z (S i)) ↔
    Z ⊓ Random.ran μ ≤ obstruction (embed μ fit) P ⊤

theorem ClosedAnswers.gdelta_of_pool (h : ClosedAnswers J P) (p : ⊥ ∈ P)
    {W : ι → ℕ → H} (good : pool W ≤ P) (all : P ≤ resolution J (pool W)) :
    GDeltaIndex μ O ι := by
  choose U above off using fun i n => h.refutes (pool_le_iff.mp good i n)
  let G i := SigmaSublocale.iInf (fun n => openSub (U i n))
  refine ⟨G, fun i => ⟨_, rfl⟩, le_antisymm ?_ (le_inf
    (le_iInf fun i => SigmaSublocale.le_iInf _ _ (above i)) (obstruction_le_ran p))⟩
  let Y := ⨅ i, G i
  apply h.forced.mp
  have ok : pool W ≤ avoids J Y := by
    apply pool_le_iff.mpr
    intro i n
    exact refute_le_avoids ⟨U i n, (iInf_le G i).trans
      (SigmaSublocale.iInf_le _ n), off i n⟩
  exact all.trans (((resolution J).monotone ok).trans
    (avoids_fixed (faithful μ fit) (hull_boolean fit)).le)

theorem ClosedAnswers.pool_of_gdelta [Nonempty ι] (h : ClosedAnswers J P) (p : ⊥ ∈ P)
    (rep : GDeltaIndex μ O ι) :
    ∃ W : ι → ℕ → H, pool W ≤ P ∧ P ≤ resolution J (pool W) := by
  obtain ⟨G, g, eq⟩ := rep
  choose U W _ sub ok using fun i => h.enlarge p
    (eq.ge.trans (inf_le_left.trans (iInf_le G i))) (g i)
  have good := (pool_le_iff (W := W) (P := P)).mpr fun i n => (ok i n).2
  have bot : ⊥ ∈ pool W := ⟨Classical.arbitrary ι, 0, bot_le⟩
  refine ⟨W, good, ((h.forced (Z := O)).mpr inf_le_left).trans
    (avoids_le_of_obstruction_le (faithful μ fit) (hull_boolean fit) bot ?_)⟩
  have ran := obstruction_le_ran (fit := fit) (D := ⊤) bot
  refine le_trans (le_inf (le_iInf fun i => le_trans
    (le_inf ?_ ran) (sub i)) ran) eq.le
  apply SigmaSublocale.le_iInf
  intro n
  have entry : W i n ∈ pool W := ⟨i, n, le_rfl⟩
  exact (obstruction_le entry (ok i n).1.symm).trans
    (carrier.le_open_iff.mpr inf_le_right)

theorem ClosedAnswers.gdelta_iff_pool [Nonempty ι] (h : ClosedAnswers J P) (p : ⊥ ∈ P) :
    GDeltaIndex μ O ι ↔ ∃ W : ι → ℕ → H, pool W ≤ P ∧ P ≤ resolution J (pool W) :=
  ⟨h.pool_of_gdelta p, fun ⟨_, good, all⟩ => h.gdelta_of_pool p good all⟩

theorem ClosedAnswers.gdelta_of_tests (h : ClosedAnswers J P) (p : ⊥ ∈ P)
    {S : ι → Set H} (fitted : ∀ i, Refinement μ fit (S i))
    (ok : ∀ i, Solves (P : Set H) (S i)) (tests : TestsRemoval μ fit P S) :
    GDeltaIndex μ O ι := by
  choose G g le rem using fun i => (h.removes ((fitted i).family fit) (ok i)).gdelta (fitted i)
  exact ⟨G, g, le_antisymm ((tests _).mp fun i => (rem i).shrink (iInf_le _ i))
    (le_inf (le_iInf le) (obstruction_le_ran p))⟩

theorem ClosedAnswers.labels_of_gdelta (h : ClosedAnswers J P)
    (possible : Solves (P : Set H) Set.univ) (rep : GDeltaIndex μ O ι) :
    ∃ S : ι → Set H, (∀ i, ByLabel J (P : Set H) (S i)) ∧ TestsRemoval μ fit P S := by
  obtain ⟨G, g, eq⟩ := rep
  obtain ⟨T, lab⟩ := (solvable_by_label fit P.lower).mp possible
  have ⟨U, ug, cover, rem⟩ := (h.removes lab.decisions.1 lab.solves).gdelta
    (lab.decisions.refinement fit)
  have p : ⊥ ∈ P := by
    obtain ⟨_, _, yes⟩ := possible
    exact P.lower bot_le (yes 0).2
  choose S ok test using fun i => h.exact_label p
    (le_inf (eq.ge.trans (inf_le_left.trans (iInf_le G i))) cover) ((g i).inf ug)
    (bot_unique ((μ.outerSub_mono inf_le_right).trans rem.null.le))
  refine ⟨S, ok, fun Z => ⟨fun all => ?_, fun sub i => ?_⟩⟩
  · exact (le_inf (le_iInf fun i => ((test i _).mp (all i)).trans inf_le_left)
      inf_le_right).trans eq.le
  exact (test i Z).mpr (sub.trans
    (le_inf (eq.ge.trans (inf_le_left.trans (iInf_le G i))) cover))

theorem ClosedAnswers.tests_iff (h : ClosedAnswers J P)
    (possible : Solves (P : Set H) Set.univ) :
    (∃ S : ι → Set H, (∀ i, Refinement μ fit (S i)) ∧
      (∀ i, Solves (P : Set H) (S i)) ∧ TestsRemoval μ fit P S) ↔ GDeltaIndex μ O ι := by
  constructor
  · rintro ⟨_, fitted, ok, tests⟩
    obtain ⟨_, _, yes⟩ := possible
    exact h.gdelta_of_tests (P.lower bot_le (yes 0).2) fitted ok tests
  intro rep
  obtain ⟨S, ok, tests⟩ := h.labels_of_gdelta possible rep
  exact ⟨S, fun i => (ok i).decisions.refinement fit, fun i => (ok i).solves, tests⟩

theorem ClosedAnswers.cheap_tests_iff (h : ClosedAnswers J P)
    (possible : Solves (P : Set H) Set.univ) (add : ∀ A ∈ P, ∀ D ∈ P, D ⊔ A ∈ P)
    {ε : ℝ} (pos : 0 < ε) :
    (∃ a : ι → Set ℕ →σ H, (∀ i, Search.mean M (a i) < ENNReal.ofReal ε) ∧
      (∀ i, Sufficient P (a i)) ∧ TestsRemoval μ fit P (fun i => labelReports J (a i))) ↔
      GDeltaIndex μ O ι := by
  constructor
  · rintro ⟨a, _, ok, tests⟩
    exact (h.tests_iff possible).mp ⟨_, fun i => (label_decisions J (a i)).refinement fit,
      fun i => ByLabel.solves ⟨_, rfl, ok i⟩, tests⟩
  intro rep
  obtain ⟨S, ok, tests⟩ := h.labels_of_gdelta possible rep
  choose a cost yes _ same using fun i => cheap_same_removals (ok i) add pos
  exact ⟨a, cost, yes, fun Z => (forall_congr' fun i => same i Z).trans (tests Z)⟩

theorem deadline_regions {A : ℕ → ℕ → X} (task : ∀ D, D ∈ P ↔ On A J D)
    (anti : ∀ k, Antitone (A k)) (rows : ∀ k, Deadlines SigmaFrameHom.id (A k)) :
    ∃ v : ℕ → ℕ → H, (∀ D, D ∈ P ↔ ∀ k, ∃ n, D ≤ v k n) ∧
      (∀ k, Monotone (v k)) ∧ ∀ k, ⊤ ∈ saturate J (oneMember (v k)) := by
  choose v c using fun k n => complemented μ fit (A k n)
  refine ⟨v, ?_, ?_, ?_⟩
  · intro D
    rw [task]
    exact forall_congr' fun k => exists_congr fun n =>
      disjoint_iff.symm.trans (disjoint_comm.trans (c k n).disjoint_left_iff)
  · exact fun k _ _ le => (c k _).Antitone (c k _) ((J).monotone (anti k le))
  intro k
  obtain ⟨W, cov, good⟩ := rows k
  refine ⟨W, by rw [cov, (J).map_top], fun i => ?_⟩
  obtain ⟨n, off⟩ := good i
  change A k n ⊓ W i = ⊥ at off
  refine ⟨n, inf_le_left.trans ((c k n).disjoint_left_iff.mp ?_)⟩
  rw [disjoint_iff, inf_comm, ← (J).map_inf, off, (J).map_bot]

theorem increasing_feasible {v : ℕ → ℕ → H}
    (task : ∀ D, D ∈ P ↔ ∀ k, ∃ n, D ≤ v k n) (mono : ∀ k, Monotone (v k))
    (rows : ∀ k, ⊤ ∈ saturate J (oneMember (v k))) : Solves (P : Set H) Set.univ := by
  have covers (k) : ⊤ ≤ σSup (v k) := by
    obtain ⟨W, cov, good⟩ := rows k
    apply cov.trans
    rw [(J).map_σSup]
    apply σSup_le
    intro i
    obtain ⟨n, le⟩ := good i
    rw [inf_top_eq] at le
    exact le.trans (le_σSup _ n)
  obtain ⟨a, _, ok⟩ := boolean_deadlines (faithful μ fit) (hull_boolean fit) mono covers
    (show (0 : ℝ) < 1 from one_pos)
  exact ⟨cells a, label_cover a, fun i => ⟨trivial, (task _).mpr fun k => by
    simpa only [inf_top_eq] using ok i k⟩⟩


theorem ClosedAnswers.gdelta_size [Nonempty ι] (h : ClosedAnswers J P)
    (basis : Certification.HasBasis X) {v : ℕ → ℕ → H}
    (task : ∀ D, D ∈ P ↔ ∀ k, ∃ n, D ≤ v k n) (mono : ∀ k, Monotone (v k))
    (rows : ∀ k, ⊤ ∈ saturate J (oneMember (v k))) (nz : O ≠ ⊥) :
    GDeltaIndex μ O ι ↔ DominatingIndex ι := by
  have p := (task ⊥).mpr fun _ => ⟨0, bot_le⟩
  have fails : ⊤ ∉ resolution J P := fun ok => nz
    ((resolution_iff_empty (faithful μ fit) (hull_boolean fit) p).mp ok)
  exact (h.gdelta_iff_pool p).trans
    (Slow.size_iff (faithful μ fit) (hull_boolean fit) basis task mono rows fails)

theorem deadline_size [Nonempty ι] (basis : Certification.HasBasis X)
    {A : ℕ → ℕ → X} (task : ∀ D, D ∈ P ↔ On A J D)
    (anti : ∀ k, Antitone (A k)) (rows : ∀ k, Deadlines SigmaFrameHom.id (A k))
    (nz : O ≠ ⊥) : GDeltaIndex μ O ι ↔ DominatingIndex ι := by
  obtain ⟨_, t, m, r⟩ := deadline_regions task anti rows
  exact (deadline_closed task).gdelta_size basis t m r nz

end
end LocaleLean.Integration.EventTask
