/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ResolvableEvent

/-! # Countably well-ordered decision lists

An event is resolvable iff countably many old positive tests, in a
well-order of priority, decide it by the first test that holds.
The order type need not be ω. There is no assertion that a negative
test, or the absence of all earlier positives, is observable.
-/

namespace LocaleLean.Integration.SimpleExtension
open SigmaValuation SigmaCompleteLattice
noncomputable section
universe u v

variable {X : Type u} {B : Type v} [SigmaFrame X] [SigmaFrame B]
  (b : X →σ B) (A : B)

/-- A countable list of tests. All regions seeing test i and none
earlier must support the same answer. T is the join of the tests. -/
def PriorityList (T : B) : Prop :=
  ∃ (I : Type) (_ : Countable I) (r : I → I → Prop) (_ : IsWellOrder I r)
    (U : I → X) (pos : I → Bool),
    (∀ Z, T ≤ Z ↔ ∀ i, b (U i) ≤ Z) ∧
    ∀ i E, E ≤ b (U i) → (∀ j, r j i → Disjoint E (b (U j))) →
      if pos i then E ≤ A else Disjoint E A

namespace PriorityList
variable {b A} {T : B}

theorem empty (b : X →σ B) (A : B) : PriorityList b A ⊥ := by
  refine ⟨Unit, inferInstance, (· < ·), inferInstance, fun _ => ⊥, fun _ => true,
    fun Z => ⟨fun _ _ => by rw [b.map_bot]; exact bot_le, fun _ => bot_le⟩, ?_⟩
  intro i E e _
  rw [b.map_bot] at e
  exact e.trans bot_le

theorem append (h : PriorityList b A T) (bool : ComplementedLattice B)
    {V : X} {D : B} (c : IsCompl T D)
    (p : Pure A (b V ⊓ D)) : PriorityList b A (T ⊔ b V) := by
  obtain ⟨I, _, r, _, U, a, cov, ok⟩ := h
  obtain ⟨t, valid⟩ : ∃ t : Bool, if t then b V ⊓ D ≤ A else Disjoint (b V ⊓ D) A :=
    p.elim (fun yes => ⟨true, yes⟩) (fun no => ⟨false, no⟩)
  refine ⟨I ⊕ Unit, inferInstance, Sum.Lex r (· < ·), inferInstance, Sum.elim U (fun _ => V),
    Sum.elim a (fun _ => t), ?_, ?_⟩
  · intro Z
    rw [sup_le_iff, cov]
    exact ⟨fun h => Sum.rec h.1 (fun _ => h.2), fun h => ⟨fun i => h (.inl i), h (.inr ())⟩⟩
  rintro (i | i) E le off
  · exact ok i E le fun j lt => off (.inl j) (.inl lt)
  have out : E ≤ D := by
    obtain ⟨C, ec⟩ := bool.exists_isCompl E
    have sub := (cov C).mpr fun j => ec.disjoint_left_iff.mp (off _ (.sep j i)).symm
    exact c.disjoint_left_iff.mp (ec.disjoint.mono_right sub)
  dsimp only [Sum.elim]
  cases t
  · exact Disjoint.mono_left (le_inf le out) valid
  exact (le_inf le out).trans valid

private theorem list_order {I : ℕ → Type} (r : ∀ n, I n → I n → Prop)
    [∀ n, IsWellOrder (I n) (r n)] : IsWellOrder (Σ n, I n) (Sigma.Lex (· < ·) r) where
  wf := by
    have well := WellFounded.psigma_lex (β := I) (s := r) Nat.lt_wfRel.wf
      (fun _ => IsWellOrder.wf)
    refine (well.onFun (f := fun x : Σ n, I n => (⟨x.1, x.2⟩ : Σ' n, I n))).mono ?_
    rintro _ _ (⟨x, y, lt⟩ | ⟨_, _, lt⟩)
    · exact PSigma.Lex.left _ _ lt
    exact PSigma.Lex.right _ lt

/-- Concatenate lists in order. Tests in an earlier block can only
shrink the region where a later answer must be correct. -/
theorem join (f : ℕ → B) (h : ∀ n, PriorityList b A (f n)) :
    PriorityList b A (σSup f) := by
  choose I ct r wo U a cov ok using h
  refine ⟨Σ n, I n, inferInstance, Sigma.Lex (· < ·) r, list_order r,
    fun x => U x.1 x.2, fun x => a x.1 x.2, ?_, ?_⟩
  · intro Z
    rw [σSup_le_iff]
    exact ⟨fun sub x => (cov x.1 _).mp (sub x.1) x.2,
      fun sub n => (cov n _).mpr fun i => sub ⟨n, i⟩⟩
  rintro ⟨n, i⟩ E le off
  exact ok n i E le (fun j lt => off ⟨n, j⟩ (Sigma.Lex.right _ _ lt))

theorem resolves (bool : ComplementedLattice B) (h : PriorityList b A ⊤) :
    Resolvable b A := by
  obtain ⟨I, _, r, ord, U, a, cov, ok⟩ := h
  intro E ne
  let S := {i | b (U i) ⊓ E ≠ ⊥}
  have hit : S.Nonempty := by
    by_contra miss
    obtain ⟨C, c⟩ := bool.exists_isCompl E
    have all : ⊤ ≤ C := (cov _).mpr fun i => c.disjoint_left_iff.mp
      (disjoint_iff.mpr (Classical.byContradiction fun bad => miss ⟨i, bad⟩))
    exact ne (bot_unique ((inf_eq_left.mpr (le_top.trans all)).ge.trans c.inf_eq_bot.le))
  obtain ⟨i, hi, first⟩ := ord.wf.has_min S hit
  have p := ok i (b (U i) ⊓ E) inf_le_left (fun j lt => Disjoint.mono_left inf_le_right
    (disjoint_iff.mpr (Classical.byContradiction fun bad => first j bad lt)).symm)
  refine ⟨_, hi, ?_⟩
  split at p
  · exact .inl p
  exact .inr p

end PriorityList

/-- The greatest region covered by a correct priority list exists by
finite faithful measure. If its complement were nonempty, resolvability
would let us append a successful rule. -/
theorem priority_iff {ν : SigmaValuation B} (faith : Random.IsFaithful ν)
    (bool : ComplementedLattice B) : PriorityList b A ⊤ ↔ Resolvable b A := by
  refine ⟨PriorityList.resolves bool, fun h => ?_⟩
  obtain ⟨T, list, greatest⟩ := Conditioning.greatest_of_σSup faith (PriorityList b A)
    ⟨⊥, PriorityList.empty _ _⟩ PriorityList.join
  obtain ⟨D, comp⟩ := bool.exists_isCompl T
  by_cases e : D = ⊥
  · have full := comp.sup_eq_top
    rw [e, sup_bot_eq] at full
    exact full ▸ list
  obtain ⟨V, hit, p⟩ := h D e
  have le : b V ≤ T := le_sup_right.trans (greatest _ (list.append bool comp p))
  exact (hit (comp.le_left_iff.mp le).eq_bot).elim

end
end LocaleLean.Integration.SimpleExtension
