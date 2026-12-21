/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.AnswerAllocation
import LocaleLean.Integration.ClopenSeries

/-! # Minimal observers for a countable sequence of clopen questions

Every countably based clopen-generated observer missing a Boolean
event admits one sequence of binary clopen covers for which there are
multiple minimal solutions. Every minimal solution is a single bit.
-/

namespace LocaleLean.Integration.EventTask
open SigmaCompleteLattice SigmaValuation Conditioning TailLaw ReportFamily Search
open SigmaSublocale (IsFitted)
noncomputable section
universe u
variable {X B : Type u} [SigmaFrame X] [SigmaFrame B]

theorem map_first (b : X →σ B) (C : ℕ → Clopen X) (n : ℕ) :
    b (first C n) =
      first (fun i => Clopen.ofIsCompl (map_compl_pair b (C i).isCompl')) n := by
  let T (i) := Clopen.ofIsCompl (map_compl_pair b (C i).isCompl')
  have eq (i) : b (seen C i).compl = (seen T i).compl := by
    induction i with
    | zero => exact b.map_top
    | succ i ih =>
      change b ((C i).compl ⊓ (seen C i).compl) =
        b (C i).compl ⊓ (seen T i).compl
      rw [b.map_inf, ih]
  rw [first, b.map_inf, eq]
  rfl

theorem map_result (b : X →σ B) (W : ℕ → X) (s : Set ℕ) :
    b (result W s) = result (fun i => b (W i)) s := by
  classical
  rw [result, b.map_σSup, result]
  exact congrArg σSup (funext (fun i => by split <;> simp))

theorem avoids_union (W : B) (F : ℕ → B) :
    Disjoint W (σSup F) ↔ ∀ i, Disjoint W (F i) := by
  refine ⟨fun h i => h.mono_right (le_σSup F i), fun h => ?_⟩
  rw [disjoint_iff, SigmaFrame.inf_σSup_eq]
  exact bot_unique (σSup_le _ _ fun i => (h i).le_bot)

/-- Disjoint old opens excluded by the two answers can be tested by
countably many clopen covering pairs, even before taking any quotient. -/
theorem encode_open_pair (base : ClopenGenerated X) (b : X →σ B)
    {E F : X} (dis : Disjoint E F) {A C : B} (a : IsCompl (b E) A) (c : IsCompl (b F) C) :
    ∃ U V : ℕ → Clopen X, (∀ i, (U i).elt ⊔ (V i).elt = ⊤) ∧
      ∀ W : B, (∀ i, W ≤ b (U i).elt ∨ W ≤ b (V i).elt) ↔ W ∈ either A C := by
  obtain ⟨K, eq⟩ := base E
  obtain ⟨L, full⟩ := base F
  have left (i) : (K i).elt ≤ E := (le_σSup (fun j => (K j).elt) i).trans eq.le
  have right (i) : (L i).elt ≤ F := (le_σSup (fun j => (L j).elt) i).trans full.le
  refine ⟨fun n => (K n.unpair.1)ᶜ, fun n => (L n.unpair.2)ᶜ, fun n => ?_, fun W => ?_⟩
  · have le := (L n.unpair.2).isCompl'.disjoint_left_iff.mp
      (dis.mono (left n.unpair.1) (right n.unpair.2))
    exact top_unique ((K n.unpair.1).isCompl'.symm.sup_eq_top.ge.trans
      (sup_le_sup_left le _))
  have e : (∀ i, W ≤ b (K i).compl) ↔ W ≤ A := by
    simp_rw [← a.disjoint_left_iff, ← eq, b.map_σSup, avoids_union]
    exact forall_congr' fun i => (map_compl_pair b (K i).isCompl').disjoint_left_iff.symm
  have f : (∀ i, W ≤ b (L i).compl) ↔ W ≤ C := by
    simp_rw [← c.disjoint_left_iff, ← full, b.map_σSup, avoids_union]
    exact forall_congr' fun i => (map_compl_pair b (L i).isCompl').disjoint_left_iff.symm
  constructor
  · intro h
    by_cases ok : W ≤ A
    · exact .inl ok
    rw [← e] at ok
    obtain ⟨i, bad⟩ := not_forall.mp ok
    refine .inr (f.mp fun j => ?_)
    have test := h (Nat.pair i j)
    simp only [Nat.unpair_pair, Clopen.compl_elt] at test
    exact test.resolve_left bad
  rintro (x | y) i
  · exact .inl (e.mpr x _)
  exact .inr (f.mpr y _)

variable {μ : SigmaValuation X} [IsFiniteValuation μ] {fit : IsFitted X}
local notation "H" => Hull μ fit
local notation "J" => embed μ fit
local notation "I" => oldInterior μ fit

theorem open_split (basis : Certification.HasBasis X) (base : ClopenGenerated X)
    {D : H} {G : X} (miss : (I).box D = ⊥) (d : IsCompl D (J G)) :
    ∃ E F : X, Disjoint E F ∧ E ⊔ F = G ∧ Adheres D (J E) ∧ Adheres D (J F) := by
  obtain ⟨C, eq⟩ := base G
  let K := fun i => Clopen.ofIsCompl (map_compl_pair J (C i).isCompl')
  have exh : IsCompl D (σSup fun n => (K n).elt) := by
    change IsCompl D (σSup fun n => J (C n).elt)
    rw [← (J).map_σSup, eq]
    exact d
  obtain ⟨s, a, b⟩ := split_exhaustion basis (C := K)
    (fun _ => Set.mem_range_self _) exh miss
  obtain ⟨dis, full⟩ := split_result C s
  refine ⟨_, _, dis, full.trans eq, ?_, ?_⟩
  · rw [map_result, funext (map_first J C)]
    exact a
  rw [map_result, funext (map_first J C)]
  exact b

/-- No double certificates make each minimal solution a single
decision. A bit may depend on how the minimal solution divides the overlap. -/
theorem minimal_bit {A C : H} (dis : Disjoint ((I).box A) ((I).box C))
    {S : Observer μ fit} (m : minimalFor (binaryMenu A C) S) :
    ∃ U : H, logic S = request fit (decideEvent U) := by
  obtain ⟨U, V, p, eq⟩ := minimal_binary_iff.mp m
  have c := IsCompl.of_eq (bot_unique (p.overlap.trans dis.le_bot)) p.cover
  have e : either U V = (decideEvent U : Set H) := by
    ext W
    exact or_congr Iff.rfl c.disjoint_left_iff.symm
  have ok := either_solves p.cover (show U ∈ S.val by rw [eq]; exact p.first)
    (show V ∈ S.val by rw [eq]; exact p.second)
  rw [e] at ok eq
  exact ⟨_, (least_iff_open S (decideEvent U)).mp
    ((least_trace_iff fit (decideEvent U).lower).mpr ⟨eq, S.property, ok⟩)⟩

/-- A fixed sequence of binary clopen covers with incompatible
minimal solutions. The event alternative is valid for every
refinement, even when it is not yet observable. -/
theorem clopen_minima (basis : Certification.HasBasis X) (base : ClopenGenerated X)
    (incomplete : ¬ Function.Surjective J) :
    ∃ (U V : ℕ → Clopen X) (A C : H), (∀ i, (U i).elt ⊔ (V i).elt = ⊤) ∧
      (∀ W, (∀ i, W ≤ J (U i).elt ∨ W ≤ J (V i).elt) ↔ W ∈ either A C) ∧
      A ⊔ C = ⊤ ∧ Allocation.free A C ≠ ⊥ ∧
      (∃ S T : Observer μ fit, minimalFor (binaryMenu A C) S ∧
        minimalFor (binaryMenu A C) T ∧ S ≠ T) ∧
      ∀ S : Observer μ fit, minimalFor (binaryMenu A C) S →
        ∃ R : H, logic S = request fit (decideEvent R) := by
  obtain ⟨D, _, pos, miss, d, ⟨G, rfl⟩⟩ := missed_closed incomplete
  obtain ⟨E, F, dis, eq, a, c⟩ := open_split basis base miss d
  obtain ⟨A, f⟩ := (hull_boolean fit).exists_isCompl (J E)
  obtain ⟨C, g⟩ := (hull_boolean fit).exists_isCompl (J F)
  obtain ⟨U, V, covers, encode⟩ := encode_open_pair base J dis f g
  have full : A ⊔ C = ⊤ := by
    have both := f.inf_sup g
    rw [← (J).map_inf, disjoint_iff.mp dis, (J).map_bot] at both
    exact both.right_unique isCompl_bot_top
  have overlap : D = A ⊓ C := by
    have both := f.sup_inf g
    rw [← (J).map_sup, eq] at both
    exact d.symm.right_unique both
  have nz : Allocation.free A C ≠ ⊥ := by
    rw [Ne, Allocation.free_eq_bot_iff, ← overlap]
    exact fun le => pos (((a.avoids f).sup_right (c.avoids g)).eq_bot_of_le le)
  have empty : Disjoint ((I).box A) ((I).box C) := by
    rw [disjoint_iff, ← (I).inf, ← overlap, miss]
  refine ⟨U, V, A, C, covers, encode, full, nz, ?_, fun _ => minimal_bit empty⟩
  let e := Allocation.minima full
  let x : Set.Iic (Allocation.free A C) := ⟨_, Set.mem_Iic.mpr le_rfl⟩
  let y : Set.Iic (Allocation.free A C) := ⟨⊥, Set.mem_Iic.mpr bot_le⟩
  exact ⟨_, _, (e x).property, (e y).property,
    fun same => nz (congrArg Subtype.val (e.injective (Subtype.ext same)))⟩


end
end LocaleLean.Integration.EventTask
