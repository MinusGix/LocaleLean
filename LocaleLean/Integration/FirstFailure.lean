/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.WitnessRestriction
import LocaleLean.Integration.ComplementedSelection

/-! # Countable constraints on a relative interval

The bottom of an interval has countable meet witnesses exactly
when countably many complemented tests cut it out inside the
upper endpoint. A first failure decomposition will give the
converse via an explicit product presentation.
-/

open Order
noncomputable section
namespace Order
variable {L : Type*} [Coframe L] {A B : L}

/-- Intrinsic to the interval, with no reference to the ambient top. -/
def IntervalWitness (A B : L) : Prop :=
  ∃ a : Set.Icc A B, a.val = A ∧ HasCountableMeetWitness a

/-- Countably many binary tests cut A out of B. -/
def RelativeTests (A B : L) : Prop :=
  ∃ c : ℕ → L, (∀ i, IsComplemented (c i)) ∧ A = B ⊓ ⨅ i, c i

theorem IntervalWitness.tests (h : IntervalWitness A B) (basis : ComplementedBasis L) :
    RelativeTests A B := by
  obtain ⟨a,e,k⟩ := h
  have l : A ≤ B := e.ge.trans a.property.2
  let S := {x : Set.Icc A B | ∃ c, IsComplemented c ∧ A ≤ c ∧ x.val = B ⊓ c}
  have n : S.Nonempty := ⟨⟨B,l,le_rfl⟩,⊤,⟨_,isCompl_top_bot⟩,le_top,(inf_top_eq _).symm⟩
  have d : ∀ y ∈ lowerBounds S, y ≤ a := by
    intro y m
    change y.val ≤ a.val
    rw [e]
    apply basis
    intro v u z
    let t : Set.Icc A B := ⟨B ⊓ v,le_inf l z,inf_le_left⟩
    exact (show y.val ≤ B ⊓ v from m (show t ∈ S from ⟨v,u,z,rfl⟩)).trans inf_le_right
  obtain ⟨T,s,ne,ct,r⟩ := k S n d
  obtain ⟨f,b⟩ := ct.exists_eq_range ne
  choose c p w g using fun i => s (b.symm ▸ Set.mem_range_self (f := f) i)
  let z : Set.Icc A B := ⟨B ⊓ ⨅ i, c i,le_inf l (le_iInf w),inf_le_left⟩
  refine ⟨c,p,le_antisymm z.property.1 ((show z.val ≤ a.val from r z ?_).trans e.le)⟩
  rw [b]
  rintro _ ⟨i,rfl⟩
  change B ⊓ ⨅ i, c i ≤ (f i).val
  rw [g]
  exact inf_le_inf le_rfl (iInf_le _ i)

theorem RelativeTests.le (t : RelativeTests A B) : A ≤ B := by
  obtain ⟨_,_,rfl⟩ := t
  exact inf_le_left

namespace FirstFailure
variable (c d : ℕ → L) (k : ∀ i, IsCompl (c i) (d i))

def prior : ℕ → L := Nat.rec ⊤ fun n x => x ⊓ c n

def exit (i : ℕ) := prior c i ⊓ d i

theorem prior_le {i j : ℕ} (l : i < j) : prior c j ≤ c i :=
  ((antitone_nat_of_succ_le (f := prior c) (fun _ => inf_le_left))
    (show i+1 ≤ j from l)).trans (inf_le_right (a := prior c i))

include k

theorem complemented (i : ℕ) : IsComplemented (exit c d i) := by
  have h (n : ℕ) : IsComplemented (prior c n) := by
    induction n with
    | zero => exact ⟨_,isCompl_top_bot⟩
    | succ n ih => exact ih.inf ⟨_,k n⟩
  exact (h i).inf ⟨_,(k i).symm⟩

theorem separated : Pairwise (fun i j => Disjoint (exit c d i) (exit c d j)) := by
  have l {i j : ℕ} (e : i < j) : Disjoint (exit c d i) (exit c d j) :=
    (k i).disjoint.symm.mono inf_le_right (inf_le_left.trans (prior_le c e))
  intro i j ne
  exact (lt_or_gt_of_ne ne).elim (fun h => l h) (fun h => (l h).symm)

theorem comparison (x y : L) :
    (∀ i, x ⊓ exit c d i ≤ y) ↔ x ≤ y ⊔ ⨅ i, c i := by
  constructor
  · intro h
    have p (n : ℕ) : x ≤ y ⊔ prior c n := by
      induction n with
      | zero => exact le_sup_of_le_right le_top
      | succ n ih =>
        change x ≤ y ⊔ prior c n ⊓ c n
        rw [sup_inf_left]
        refine le_inf ih ((k n).symm.le_sup_right_iff_inf_left_le.mpr ?_)
        have a := inf_le_inf_right (d n) ih
        rw [inf_sup_right] at a
        refine le_trans (le_inf inf_le_left a) ?_
        rw [inf_sup_left]
        exact sup_le (inf_le_right.trans inf_le_left) (h n)
    rw [sup_iInf_eq]
    exact le_iInf fun i => (p (i+1)).trans (sup_le_sup le_rfl inf_le_right)
  intro l i
  exact (inf_le_inf_left _ inf_le_right).trans ((k i).symm.inf_left_le_of_le_sup_right
    (l.trans (sup_le_sup le_rfl (iInf_le _ i))))

end FirstFailure
end Order
end
