/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.Overlap
import LocaleLean.Integration.BinaryPromotion

/-! # Splitting the neighbourhoods of a missed event

Given a countable basis, any nontrivial refinement problem already
gives two incompatible one-bit solutions. The obstruction can be
made by splitting a countable exhaustion by old closed events.
-/

namespace LocaleLean.Integration.EventTask
open SigmaCompleteLattice SigmaValuation Conditioning TailLaw ReportFamily Search
open SigmaSublocale (IsFitted)
noncomputable section
universe u
variable {X : Type u} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]
  {fit : IsFitted X}
local notation "H" => Hull μ fit
local notation "J" => embed μ fit
local notation "I" => oldInterior μ fit

variable {D F G E : Hull μ fit}

/-- A nontrivial observer misses an entire nonzero closed event. -/
theorem missed_closed (incomplete : ¬ Function.Surjective J) :
    ∃ D G : H, D ≠ ⊥ ∧ (I).box D = ⊥ ∧ IsCompl D G ∧ G ∈ Set.range J := by
  by_contra none
  apply incomplete
  intro F
  obtain ⟨K, c⟩ := (hull_boolean fit).exists_isCompl ((I).box F)
  obtain ⟨U, W, d, e⟩ := (hull_covers fit).normal_form
    (faithful μ fit) (complemented μ fit) (F ⊓ K)
  have zero (i) : W i = ⊥ := by
    by_contra nz
    have sub := (le_σSup W i).trans e.le
    refine none ⟨_, _, nz, ?_, (d i).symm, Set.mem_range_self _⟩
    exact bot_unique ((le_inf ((I).mono (sub.trans inf_le_left))
      (((I).le _).trans (sub.trans inf_le_right))).trans c.inf_eq_bot.le)
  apply old_fixed.mp
  apply le_antisymm ((I).le _)
  rw [← c.inf_right_eq_bot_iff, ← e, funext zero, σSup_const]

/-- Every old report meeting D also meets E. This says D lies in
the closure of E as computed by the original interior. -/
def Adheres (D E : H) : Prop :=
  ∀ W ∈ Set.range J, W ⊓ D ≠ ⊥ → W ⊓ E ≠ ⊥

theorem Adheres.avoids (h : Adheres D E) (c : IsCompl E F) :
    Disjoint D ((I).box F) := by
  rw [disjoint_comm, disjoint_iff]
  by_contra nz
  exact h _ (old_report _) nz (c.inf_left_eq_bot_iff.mpr ((I).le _))

theorem Adheres.obstructs (a : Adheres D E) (b : Adheres D F) (pos : D ≠ ⊥)
    (d : IsCompl D (E ⊔ F)) (dis : Disjoint E F) : ¬ CoversOverlap μ fit := by
  obtain ⟨A, e⟩ := (hull_boolean fit).exists_isCompl E
  obtain ⟨C, f⟩ := (hull_boolean fit).exists_isCompl F
  have full : A ⊔ C = ⊤ := by
    have co := e.inf_sup f
    rw [disjoint_iff.mp dis] at co
    exact co.right_unique isCompl_bot_top
  have le : D ≤ A ⊓ C := le_inf
    (e.disjoint_left_iff.mp (d.disjoint.mono_right le_sup_left))
    (f.disjoint_left_iff.mp (d.disjoint.mono_right le_sup_right))
  intro h
  exact pos (((a.avoids e).sup_right (b.avoids f)).eq_bot_of_le (le.trans (h A C full)))

theorem split_indices (P : ℕ → ℕ → Prop) (Q : ℕ → Prop)
    (many : ∀ i, Q i → ∀ n, ∃ k ≥ n, P i k) :
    ∃ s : Set ℕ, ∀ i, Q i → (∃ n ∈ s, P i n) ∧ (∃ n ∉ s, P i n) := by
  have possible (i n : ℕ) : ∃ k ≥ n, Q i → P i k := by
    by_cases h : Q i
    · obtain ⟨k, le, ok⟩ := many i h n
      exact ⟨k, le, fun _ => ok⟩
    exact ⟨n, le_rfl, fun p => (h p).elim⟩
  choose g ge good using possible
  let f : ℕ → ℕ := Nat.rec 0 (fun n v => g n.unpair.1 (v+1))
  have mono : StrictMono f := strictMono_nat_of_lt_succ fun n => ge _ _
  let index (i k) := f (Nat.pair i k + 1)
  have ok (i k) : Q i → P i (index i k) := by
    change Q i → P i (g (Nat.pair i k).unpair.1 (f (Nat.pair i k) + 1))
    rw [Nat.unpair_pair]
    exact good _ _
  refine ⟨Set.range (fun n => index n 0), fun i h =>
    ⟨⟨_, Set.mem_range_self i, ok i 0 h⟩, _, ?_, ok i 1 h⟩⟩
  rintro ⟨j, eq⟩
  have e : Nat.pair j 0 = Nat.pair i 1 := Nat.succ.inj (mono.injective eq)
  have := congrArg Nat.unpair e
  simp at this

variable {C : ℕ → Clopen (Hull μ fit)}

theorem seen_compl_old (closed : ∀ i, (C i).compl ∈ Set.range J) (n : ℕ) :
    (seen C n).compl ∈ Set.range J := by
  have fam := (original fit μ).family fit
  induction n with
  | zero => exact ⟨⊤, (J).map_top⟩
  | succ n ih => exact fam.inf (closed n) ih

theorem hits_late (closed : ∀ i, (C i).compl ∈ Set.range J)
    (exhaust : IsCompl D (σSup fun n => (C n).elt)) (miss : (I).box D = ⊥)
    {W : H} (w : W ∈ Set.range J) (hit : W ⊓ D ≠ ⊥) (n : ℕ) :
    ∃ k ≥ n, W ⊓ first C k ≠ ⊥ := by
  by_contra! none
  let V := W ⊓ (seen C n).compl
  have old : V ∈ Set.range J := ((original fit μ).family fit).inf w (seen_compl_old closed n)
  have sub : V ≤ D := by
    rw [← exhaust.inf_right_eq_bot_iff, ← first_union, SigmaFrame.inf_σSup_eq]
    apply bot_unique
    apply σSup_le
    intro i
    rcases lt_or_ge i n with l | r
    · have le : first C i ≤ (seen C n).elt := by
        rw [seen_eq]
        exact inf_le_left.trans (le_partialSup (fun j => (C j).elt) l)
      exact (le_inf (inf_le_left.trans inf_le_right)
        (inf_le_right.trans le)).trans (seen C n).isCompl'.symm.inf_eq_bot.le
    exact (inf_le_inf_right _ inf_le_left).trans (none _ r).le
  have le : D ≤ (seen C n).compl := by
    apply (seen C n).isCompl'.disjoint_left_iff.mp
    rw [seen_eq]
    exact exhaust.disjoint.mono_right (partialSup_le_σSup _ _)
  exact hit (bot_unique ((inf_le_inf_left W le).trans ((old_le old sub).trans miss.le)))

theorem split_exhaustion (basis : Certification.HasBasis X)
    (closed : ∀ i, (C i).compl ∈ Set.range J)
    (exhaust : IsCompl D (σSup fun n => (C n).elt)) (miss : (I).box D = ⊥) :
    ∃ s : Set ℕ, Adheres D (result (first C) s) ∧ Adheres D (result (first C) sᶜ) := by
  obtain ⟨U, detect⟩ := basis
  obtain ⟨s, both⟩ := split_indices (fun i k => J (U i) ⊓ first C k ≠ ⊥)
    (fun i => J (U i) ⊓ D ≠ ⊥)
    (fun i h => hits_late closed exhaust miss (Set.mem_range_self _) h)
  have cover (t : Set ℕ)
      (hit : ∀ i, J (U i) ⊓ D ≠ ⊥ → ∃ k ∈ t, J (U i) ⊓ first C k ≠ ⊥) :
      Adheres D (result (first C) t) := by
    rintro _ ⟨V, rfl⟩ nz z
    obtain ⟨i, sub, pos⟩ := basis_hit_sub J detect nz
    obtain ⟨k, mem, ne⟩ := hit i pos
    exact ne (bot_unique ((inf_le_inf ((J).monotone sub) (le_result mem)).trans z.le))
  exact ⟨s, cover _ fun i h => (both i h).1, cover _ fun i h => (both i h).2⟩

theorem split_result {B : Type*} [SigmaFrame B] (W : ℕ → Clopen B) (s : Set ℕ) :
    Disjoint (result (first W) s) (result (first W) sᶜ) ∧
    result (first W) s ⊔ result (first W) sᶜ = σSup fun n => (W n).elt := by
  classical
  constructor
  · rw [disjoint_iff, result, result, SigmaFrame.σSup_inf_eq]
    apply bot_unique
    apply σSup_le
    intro i
    rw [SigmaFrame.inf_σSup_eq]
    apply σSup_le
    intro j
    split_ifs with h k
    · exact (first_disjoint W (show i ≠ j from fun e => k (e ▸ h))).le_bot
    all_goals simp
  rw [← first_union]
  refine le_antisymm (sup_le (result_le.mpr fun i _ => le_σSup _ i)
    (result_le.mpr fun i _ => le_σSup _ i)) (σSup_le _ _ fun i => ?_)
  by_cases h : i ∈ s
  · exact (le_result h).trans le_sup_left
  exact (le_result (show i ∈ sᶜ from h)).trans le_sup_right

theorem split_boundary (basis : Certification.HasBasis X)
    (pos : D ≠ ⊥) (miss : (I).box D = ⊥) (d : IsCompl D G) :
    ∃ E F : H, Disjoint E F ∧ E ⊔ F = G ∧ E ≠ ⊥ ∧ F ≠ ⊥ ∧
      Adheres D E ∧ Adheres D F := by
  obtain ⟨U, W, c, cov⟩ := (hull_covers fit).normal_form
    (faithful μ fit) (complemented μ fit) G
  let K := fun i => (⟨W i, J (U i), (c i).symm⟩ : Clopen H)
  have full : IsCompl D (σSup fun n => (K n).elt) := cov.symm ▸ d
  obtain ⟨s, a, b⟩ := split_exhaustion basis (C := K) (fun _ => Set.mem_range_self _) full miss
  have ne (E) (e : Adheres D E) : E ≠ ⊥ := by
    simpa only [SigmaFrameHom.map_top, top_inf_eq] using
      e _ (Set.mem_range_self ⊤) (by rw [SigmaFrameHom.map_top, top_inf_eq]; exact pos)
  obtain ⟨dis, eq⟩ := split_result K s
  exact ⟨_, _, dis, eq.trans cov, ne _ a, ne _ b, a, b⟩

/-- With a countable basis the overlap law forces full observation. -/
theorem overlap_iff_onto (basis : Certification.HasBasis X) :
    CoversOverlap μ fit ↔ Function.Surjective J := by
  constructor
  · intro h
    by_contra incomplete
    obtain ⟨D, G, pos, miss, d, _⟩ := missed_closed incomplete
    obtain ⟨E, F, dis, rfl, _, _, a, b⟩ := split_boundary basis pos miss d
    exact a.obstructs b pos d dis h
  intro onto A C _
  exact (inf_le_left.trans (old_fixed.mpr (onto A)).ge).trans le_sup_left

theorem based_least_iff (basis : Certification.HasBasis X) :
    (∀ P : LowerSet H, Solves (P : Set H) Set.univ →
      ∃ S, IsLeast {T | Refinement μ fit T ∧ Solves P T} S) ↔ Function.Surjective J :=
  all_least_iff.trans (overlap_iff_onto basis)

/-- A countably based Boolean observer has a covering list of atoms
when its reports are interpreted faithfully. -/
theorem onto_openAtoms (basis : Certification.HasBasis X)
    (faith : Random.IsFaithful μ) (onto : Function.Surjective J) :
    Certification.OpenAtoms J := by
  have full : FullPieces J := by
    intro E ne
    refine ⟨E, le_rfl, ne, fun A le => ?_⟩
    obtain ⟨V, eq⟩ := onto A
    exact ⟨V, by rw [eq, inf_eq_left.mpr le]⟩
  have atomic := (fullPieces_iff_atoms J (faithful μ fit) (hull_boolean fit) basis).mp full
  obtain ⟨W, good, max⟩ := countable_join (faithful μ fit) {A | IsAtom A}
  have cov : σSup W = ⊤ := by
    obtain ⟨E, d⟩ := (hull_boolean fit).exists_isCompl (σSup W)
    by_cases e : E = ⊥
    · exact d.symm.right_unique (by rw [e]; exact isCompl_bot_top)
    obtain ⟨V, a⟩ := atomic E e
    exact (a.1 (bot_unique ((le_inf (max _ a) inf_le_right).trans d.inf_eq_bot.le))).elim
  choose V e using fun i => onto (W i)
  refine ⟨V, injective_of_faithful μ fit faith ?_, fun i _ => ?_⟩
  · rw [(J).map_σSup, funext e, cov, (J).map_top]
  change J (V i) = ⊥ ∨ IsAtom (J (V i))
  rw [e]
  exact (good i).symm

/-- Universal promotion of separate answers, and existence of least
refinements for every feasible task, coincide in this setting. -/
theorem based_promotion_iff (basis : Certification.HasBasis X) (faith : Random.IsFaithful μ) :
    Certification.BinaryPromotion X ↔
      ∀ P : LowerSet H, Solves (P : Set H) Set.univ →
        ∃ S, IsLeast {T | Refinement μ fit T ∧ Solves P T} S := by
  rw [based_least_iff basis, Certification.measured_binary_iff fit faith]
  exact ⟨Certification.openAtoms_onto J, onto_openAtoms basis faith⟩


end
end LocaleLean.Integration.EventTask
