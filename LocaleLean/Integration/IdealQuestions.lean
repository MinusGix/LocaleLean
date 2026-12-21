/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.TraceObserver
import LocaleLean.SigmaFrame.Regular
import LocaleLean.Integration.BooleanChoices

/-! # Weakening observers for questions given by order ideals

An answer is available on a smaller patch whenever it is available
on a larger one, and two patches supporting answers can be combined.
The second property holds in particular for increasing answer menus.

On a countably based regular old observer, separate availability
allows each additional test to be omitted inside *any* fitted solution.
No regularity of the proposed refinement is required.
-/

namespace LocaleLean.Integration
open SigmaCompleteLattice SigmaValuation Conditioning
open SigmaSublocale (IsFitted)
noncomputable section
universe u v

namespace Certification
variable {X : Type u} {B : Type v} [SigmaFrame X] [SigmaFrame B]

/-- Each question has old local answers, with room to shrink the cover. -/
def RatherBelowCovers (b : X →σ B) (P : ℕ → Order.Ideal B) : Prop :=
  ∀ k, ∃ W V : ℕ → X, σSup W = ⊤ ∧ ∀ i, RatherBelow (W i) (V i) ∧ b (V i) ∈ P k

/-- The question ideals consist of events in the larger algebra.
The cover members must actually be observable. -/
def SolvesIdeals (P : ℕ → Order.Ideal B) (S : Set B) : Prop :=
  ∃ W : ℕ → B, σSup W = ⊤ ∧ ∀ i, W i ∈ S ∧ ∀ k, W i ∈ P k

variable {b : X →σ B} {P : ℕ → Order.Ideal B}

theorem ratherBelowCovers_of_regular [IsRegularσFrame X]
    (separate : ∀ k, ∃ V : ℕ → X, σSup V = ⊤ ∧ ∀ i, b (V i) ∈ P k) :
    RatherBelowCovers b P := by
  intro k
  obtain ⟨V, cov, ok⟩ := separate k
  choose W below eq using fun i => IsRegularσFrame.exists_rather_below (V i)
  let R (p : ℕ) := W p.unpair.1 p.unpair.2
  refine ⟨R, fun p => V p.unpair.1, top_unique ?_, fun p =>
    ⟨below _ _, ok _⟩⟩
  rw [← cov]
  apply σSup_le
  intro i
  rw [eq i]
  apply σSup_le
  intro j
  simpa only [R, Nat.unpair_pair] using le_σSup R (Nat.pair i j)

/-- Encode the shrunken covers by an auxiliary deadline problem.
Any good closed region for it has a neighbourhood in each question
ideal, with a potentially different neighbourhood for every question. -/
theorem RatherBelowCovers.alarms (h : RatherBelowCovers b P) :
    ∃ A : ℕ → ℕ → X, (∀ k, Antitone (A k)) ∧ (∀ k, TailLaw.Deadlines SigmaFrameHom.id (A k)) ∧
      ∀ E, TailLaw.Off A E → ∀ k, ∃ G, G ⊔ E = ⊤ ∧ b G ∈ P k := by
  choose W V cover ok using h
  choose Z disj full using fun k i => (ok k i).1
  let A (k n) := (Finset.range n).inf (Z k)
  refine ⟨A, fun k n m le => Finset.inf_mono (Finset.range_mono le),
    fun k => ⟨W k, cover k, fun i => ⟨i+1, ?_⟩⟩, fun E good k => ?_⟩
  · have bound : A k (i+1) ≤ Z k i :=
      Finset.inf_le (Finset.mem_range.mpr (Nat.lt_succ_self i))
    rw [inf_comm]
    exact bot_unique ((inf_le_inf_left _ bound).trans (disj k i).le)
  obtain ⟨n, le⟩ := good k
  have valid (m) : b (partialSup (V k) m) ∈ P k := by
    induction m with
    | zero => rw [partialSup_zero, SigmaFrameHom.map_bot]; exact (P k).bot_mem
    | succ m ih =>
      rw [partialSup_succ, SigmaFrameHom.map_sup]
      exact Order.Ideal.sup_mem (ok k m).2 ih
  refine ⟨_, top_unique (le_trans ?_ (sup_le_sup_left le _)), valid n⟩
  unfold A
  rw [sup_comm, Finset.inf_sup_distrib_right]
  apply Finset.le_inf
  intro i hi
  rw [sup_comm]
  exact (full k i).ge.trans
    (sup_le_sup_right (le_partialSup (V k) (Finset.mem_range.mp hi)) _)

/-- A countable join lies in the ideal if a tail has a common upper
bound in the ideal, and the finitely many earlier terms belong to it. -/
private theorem join_of_tail {I : Order.Ideal B} {W : ℕ → B} (ok : ∀ i, W i ∈ I)
    {G : B} (g : G ∈ I) (k : ℕ) (tail : ∀ i ≥ k, W i ≤ G) : σSup W ∈ I := by
  have finite (n) : partialSup W n ∈ I := by
    induction n with
    | zero => rw [partialSup_zero]; exact I.bot_mem
    | succ n ih => rw [partialSup_succ]; exact Order.Ideal.sup_mem (ok n) ih
  refine I.lower (σSup_le W _ fun i => ?_) (Order.Ideal.sup_mem (finite k) g)
  rcases lt_or_ge i k with lt | ge
  · exact (le_partialSup W lt).trans le_sup_left
  exact (tail i ge).trans le_sup_right

/-- Any solving family can put a single good report around a closed
region which has separate old neighbourhoods for each question. -/
theorem SolvesIdeals.neighbourhood {S : Set B} (s : ReportFamily b S)
    (solve : SolvesIdeals P S) {E : X}
    (localGood : ∀ k, ∃ G, G ⊔ E = ⊤ ∧ b G ∈ P k) :
    ∃ D ∈ S, D ⊔ b E = ⊤ ∧ ∀ k, D ∈ P k := by
  choose G top good using localGood
  obtain ⟨W, cov, ok⟩ := solve
  let L (i : ℕ) := (Finset.range (i+1)).inf G
  let R (i) := W i ⊓ b (L i)
  refine ⟨σSup R, s.join _ (fun i => s.inf (ok i).1 (s.old _)), top_unique ?_, fun k => ?_⟩
  · rw [← cov]
    apply σSup_le
    intro i
    have eq : L i ⊔ E = ⊤ := by
      unfold L
      rw [Finset.inf_sup_distrib_right]
      exact top_unique (Finset.le_inf fun k _ => (top k).ge)
    rw [← inf_top_eq (W i), ← b.map_top, ← eq, b.map_sup, inf_sup_left]
    exact sup_le_sup (le_σSup R i) inf_le_right
  refine join_of_tail (fun i => (P k).lower inf_le_left ((ok i).2 k)) (good k) k ?_
  exact fun i le => inf_le_right.trans (b.monotone
    (Finset.inf_le (Finset.mem_range.mpr (Nat.lt_succ_of_le le))))

end Certification

namespace TailLaw
open Certification
variable {X : Type u} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]
  (fit : IsFitted X) (faith : Random.IsFaithful μ) (basis : HasBasis X)
  {S : Set (Hull μ fit)} {P : ℕ → Order.Ideal (Hull μ fit)}

local notation "H" => Hull μ fit
local notation "J" => embed μ fit

include fit in
/-- One good neighbourhood of the region suffices to preserve solvability
when all new distinctions there are forgotten. -/
theorem restrict_solves (s : ReportFamily J S) (solve : SolvesIdeals P S)
    {E : H} (good : ∃ D ∈ S, D ⊔ E = ⊤ ∧ ∀ k, D ∈ P k) :
    SolvesIdeals P (RestrictTrace μ fit S E) := by
  obtain ⟨D, d, top, ok⟩ := good
  obtain ⟨W, cov, valid⟩ := solve
  refine ⟨fun i => W i ⊔ D, top_unique (cov.ge.trans
    (σSup_le_σSup fun _ => le_sup_left)), fun i => ⟨⟨s.sup (valid i).1 d, ⊤, ?_⟩,
      fun k => Order.Ideal.sup_mem ((valid i).2 k) (ok k)⟩⟩
  rw [sup_assoc, top, sup_top_eq, SigmaFrameHom.map_top, top_sup_eq]

include fit faith basis in
/-- Omit an arbitrary additional test within the given solving observer.
Only the separate old covers need room to shrink. -/
theorem omit_of_ratherBelowCovers (covers : RatherBelowCovers J P) (ref : Refinement μ fit S)
    (solve : SolvesIdeals P S) {F : H} (fresh : F ∉ Set.range J) :
    ∃ T, Refinement μ fit T ∧ SolvesIdeals P T ∧ T ⊆ S ∧ F ∉ T := by
  obtain ⟨A, anti, rows, localGood⟩ := covers.alarms
  obtain ⟨E, good, block⟩ := obstruct_trace fit faith anti rows basis fresh
  have s := ref.family fit
  have ok := solve.neighbourhood s (localGood _ good)
  refine ⟨_, ref.restrictTrace fit (s.old E), restrict_solves fit s solve ok,
    fun _ h => h.1, fun h => ?_⟩
  obtain ⟨V, eq⟩ := h.2
  exact block V eq

include fit faith basis in
/-- On a regular countably based old observer any minimal fitted solution
of separately available ideal questions must be the old observer. -/
theorem strictly_weaken_ideals [IsRegularσFrame X]
    (separate : ∀ k, ∃ W : ℕ → X, σSup W = ⊤ ∧ ∀ i, J (W i) ∈ P k)
    (ref : Refinement μ fit S) (solve : SolvesIdeals P S)
    (extra : S ≠ Set.range J) :
    ∃ T, Refinement μ fit T ∧ SolvesIdeals P T ∧ T ⊂ S := by
  obtain ⟨F, f, fresh⟩ := Set.not_subset.mp
    (show ¬ S ⊆ Set.range J from fun le => extra (Set.Subset.antisymm le ref.1))
  obtain ⟨T, r, ok, sub, miss⟩ := omit_of_ratherBelowCovers fit faith basis
    (ratherBelowCovers_of_regular separate) ref solve fresh
  exact ⟨T, r, ok, (Set.ssubset_iff_of_subset sub).mpr ⟨_, f, miss⟩⟩

/-- Regions having some deadline for a decreasing open alarm form an
order ideal. A union of two regions can use the larger deadline. -/
def deadlineIdeal {B : Type v} [SigmaFrame B] (b : X →σ B)
    {D : ℕ → X} (anti : Antitone D) : Order.Ideal B where
  carrier := {W | ∃ n, b (D n) ⊓ W = ⊥}
  lower' := by
    rintro U V le ⟨n, off⟩
    exact ⟨n, bot_unique ((inf_le_inf_left _ le).trans off.le)⟩
  nonempty' := ⟨⊥, 0, inf_bot_eq _⟩
  directed' := by
    rintro U ⟨i, hi⟩ V ⟨j, hj⟩
    refine ⟨U ⊔ V, ⟨max i j, ?_⟩, le_sup_left, le_sup_right⟩
    rw [inf_sup_left]
    exact bot_unique (sup_le
      ((inf_le_inf_right _ (b.monotone (anti (le_max_left _ _)))).trans hi.le)
      ((inf_le_inf_right _ (b.monotone (anti (le_max_right _ _)))).trans hj.le))

include fit faith basis in
/-- In particular no strict fitted refinement is minimal for separately
available decreasing open alarms on this base. Clopenness is unnecessary. -/
theorem strictly_weaken [IsRegularσFrame X] {A : ℕ → ℕ → X}
    (anti : ∀ k, Antitone (A k)) (rows : ∀ k, Deadlines SigmaFrameHom.id (A k))
    (ref : Refinement μ fit S) (solve : Solves μ fit A S) (extra : S ≠ Set.range J) :
    ∃ T, Refinement μ fit T ∧ Solves μ fit A T ∧ T ⊂ S := by
  refine strictly_weaken_ideals fit faith basis
    (P := fun k => deadlineIdeal J (anti k)) ?_ ref solve extra
  intro k
  obtain ⟨W, cov, ok⟩ := rows k
  refine ⟨W, cov, fun i => ?_⟩
  obtain ⟨n, off⟩ := ok i
  exact ⟨n, by rw [← map_inf, show A k n ⊓ W i = ⊥ from off, SigmaFrameHom.map_bot]⟩

end TailLaw
end
end LocaleLean.Integration
