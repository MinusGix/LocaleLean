/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CountableHitTests

/-! # Recognizing countable covers in the algebra of complemented elements

A disjoint sequence with a supremum need not exhaust that supremum when
tested against all regions. The extra condition that every subsequence has
a supremum detects precisely this failure under countable hit tests.
-/

open LocaleLean.Integration

namespace Order
variable {L : Type*} [Coframe L]
section
variable {C : Type*} [PartialOrder C] [OrderBot C]

/-- Pure order data. All subfamilies must have joins. -/
structure PartitionSum (f : ℕ → C) (a : C) : Prop where
  pair : Pairwise (fun i j => Disjoint (f i) (f j))
  lub : IsLUB (Set.range f) a
  sub : ∀ S : Set ℕ, ∃ v, IsLUB (f '' S) v

end

variable {C : Type*} [BooleanAlgebra C]
namespace PartitionSum
variable {f : ℕ → C} {a : C}

theorem separate (h : PartitionSum f a) (S : Set ℕ) :
    ∃ v, (∀ i ∈ S, f i ≤ v) ∧ ∀ j ∉ S, f j ≤ vᶜ := by
  obtain ⟨v,t⟩ := h.sub S
  refine ⟨v,fun i hi => t.1 ⟨i,hi,rfl⟩,fun j hj => le_compl_iff_le_compl.mpr (t.2 ?_)⟩
  rintro _ ⟨i,hi,rfl⟩
  exact le_compl_iff_disjoint_right.mpr (h.pair (fun e => hj (e ▸ hi)))

/-- Finite prefixes, used for removing earlier pieces. -/
def before (f : ℕ → C) : ℕ → C
  | 0 => ⊥
  | n+1 => before f n ⊔ f n

theorem before_le (n : ℕ) : before f n ≤ a ↔ ∀ j < n, f j ≤ a := by
  induction n with
  | zero => simp [before]
  | succ n ih =>
    rw [before,sup_le_iff,ih]
    exact ⟨fun h j g => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ g)).elim
      (h.1 j) (fun e => e.symm ▸ h.2),
      fun h => ⟨fun j g => h j (Nat.lt_succ_of_lt g),h n (Nat.lt_succ_self _)⟩⟩

end PartitionSum

/-- The complement of the proposed sum is the meet of the complements
in the full coframe. -/
def RegionsCover (f : ℕ → Clopen L) (a : Clopen L) : Prop :=
  ∀ Y : L, Y ≤ a.compl ↔ ∀ i, Y ≤ (f i).compl

namespace RegionsCover
variable {f : ℕ → Clopen L} {a b : Clopen L}

theorem iff_meet : RegionsCover f a ↔ (⨅ i, (f i).compl) = a.compl := by
  constructor
  · intro h
    exact le_antisymm ((h _).mpr (iInf_le _)) (le_iInf ((h _).mp le_rfl))
  intro e Y
  rw [← e, le_iInf_iff]

theorem le (h : RegionsCover f a) (i : ℕ) : f i ≤ a :=
  compl_le_compl_iff_le.mp (show a.compl ≤ (f i).compl from (h _).mp le_rfl i)

theorem lub (h : RegionsCover f a) : IsLUB (Set.range f) a := by
  refine ⟨?_,fun b t => compl_le_compl_iff_le.mp (show b.compl ≤ a.compl from ?_)⟩
  · rintro _ ⟨i,rfl⟩
    exact h.le i
  exact (h _).mpr fun i => compl_le_compl_iff_le.mpr (t (Set.mem_range_self i))

/-- Restricting a genuine partition to any subset of the indices
again gives a complemented region. -/
theorem restrict (h : RegionsCover f a) (p : Pairwise (fun i j => Disjoint (f i) (f j)))
    (S : Set ℕ) : ∃ v : Clopen L, ∀ Y : L, Y ≤ v.compl ↔ ∀ i ∈ S, Y ≤ (f i).compl := by
  let V := ⨅ i : S, (f i).compl
  let U := a.elt ⊓ ⨅ j : ↥(Sᶜ), (f j).compl
  have step (i : ℕ) (hi : i ∈ S) : (f i).elt ≤ U := by
    refine le_inf (h.le i) (le_iInf fun j => ?_)
    change f i ≤ (f j)ᶜ
    exact le_compl_iff_disjoint_right.mpr
      (p (show i ≠ j.val from fun e => j.property (e ▸ hi)))
  have t : IsCompl U V := by
    apply IsCompl.of_eq
    · apply bot_unique
      refine a.isCompl'.disjoint (inf_le_left.trans inf_le_left) ((h _).mpr fun i => ?_)
      by_cases e : i ∈ S
      · exact inf_le_right.trans (iInf_le _ (⟨i,e⟩ : S))
      exact inf_le_left.trans (inf_le_right.trans (iInf_le _ (⟨i,e⟩ : ↥(Sᶜ))))
    apply top_unique
    unfold V
    rw [sup_iInf_eq]
    exact le_iInf fun i => (f i).isCompl'.sup_eq_top.ge.trans
      (sup_le_sup_right (step i i.property) _)
  refine ⟨⟨U,V,t⟩,fun Y => ?_⟩
  exact ⟨fun e i g => e.trans (iInf_le _ (⟨i,g⟩ : S)),
    fun e => le_iInf fun i => e i i.property⟩

theorem partition (h : RegionsCover f a) (p : Pairwise (fun i j => Disjoint (f i) (f j))) :
    PartitionSum f a := by
  refine ⟨p,h.lub,fun S => ?_⟩
  obtain ⟨v,e⟩ := h.restrict p S
  refine ⟨v,?_,fun b t => compl_le_compl_iff_le.mp (show b.compl ≤ v.compl from ?_)⟩
  · rintro _ ⟨i,g,rfl⟩
    exact compl_le_compl_iff_le.mp ((e _).mp le_rfl i g)
  exact (e _).mpr fun i g => compl_le_compl_iff_le.mpr (t ⟨i,g,rfl⟩)

end RegionsCover
end Order
