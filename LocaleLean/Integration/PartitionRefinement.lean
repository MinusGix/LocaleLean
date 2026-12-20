/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PartitionSum
import LocaleLean.Integration.NullEnvelope

/-! # Countable disjoint refinements for containment tests -/

open LocaleLean.Integration

namespace Order
variable {L : Type*} [Coframe L]
variable {C : Type*} [BooleanAlgebra C]
namespace PartitionSum

/-- Disjointize a sequence and cut it down to the proposed target. -/
def refineSeq (f : ℕ → C) (a : C) (i : ℕ) := a ⊓ f i ⊓ (before f i)ᶜ

theorem refine_le (f : ℕ → C) (a : C) (i : ℕ) : refineSeq f a i ≤ f i :=
  inf_le_left.trans inf_le_right

theorem refine_pair (f : ℕ → C) (a : C) :
    Pairwise (fun i j => Disjoint (refineSeq f a i) (refineSeq f a j)) := by
  have h (i j : ℕ) (g : i < j) : Disjoint (refineSeq f a i) (refineSeq f a j) :=
    isCompl_compl.disjoint.mono
      ((refine_le _ _ _).trans ((before_le (f := f) j).mp le_rfl i g)) inf_le_right
  intro i j n
  exact (lt_or_gt_of_ne n).elim (h i j) (fun m => (h j i m).symm)

theorem refine_miss (f : ℕ → Clopen L) (a : Clopen L) (Y : L) :
    (∀ i, Y ≤ (refineSeq f a i).compl) ↔ ∀ i, Y ⊓ a.elt ≤ (f i).compl := by
  constructor
  · intro z
    have d (n : ℕ) (e : Y ⊓ a.elt ≤ (before f n).compl) :
        Y ⊓ a.elt ≤ (f n).compl := by
      apply (f n).isCompl'.le_right_iff.mpr
      apply disjoint_iff.mpr
      apply bot_unique
      apply (refineSeq f a n).isCompl'.disjoint _ (inf_le_left.trans (inf_le_left.trans (z n)))
      exact le_inf (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (inf_le_left.trans e)
    have m (n : ℕ) : Y ⊓ a.elt ≤ (before f n).compl := by
      induction n with
      | zero => exact le_top
      | succ i ih => exact le_inf ih (d i ih)
    exact fun i => d i (m i)
  intro z i
  apply (refineSeq f a i).isCompl'.le_right_iff.mpr
  apply disjoint_iff.mpr
  exact bot_unique ((f i).isCompl'.disjoint (inf_le_right.trans (refine_le f a i))
    ((le_inf inf_le_left (inf_le_right.trans
      (inf_le_left.trans inf_le_left))).trans (z i)))

theorem refine_cover (f : ℕ → Clopen L) (a : Clopen L)
    (h : ∀ Y : L, (∀ i, Y ≤ (f i).compl) → Y ≤ a.compl) :
    RegionsCover (refineSeq f a) a := by
  intro Y
  constructor
  · exact fun z i => z.trans (show aᶜ ≤ (refineSeq f a i)ᶜ from
      compl_le_compl_iff_le.mpr (inf_le_left.trans inf_le_left))
  intro z
  exact a.isCompl'.le_right_iff.mpr (disjoint_iff.mpr (bot_unique
    (a.isCompl'.disjoint inf_le_right (h _ ((refine_miss f a Y).mp z)))))

end PartitionSum

/-- Realization in the coframe, using one constraint per member. -/
noncomputable def avoidAll (I : Set (Clopen L)) := ⨅ c : I, c.val.compl

theorem le_avoidAll {I : Set (Clopen L)} {Y : L} :
    Y ≤ avoidAll I ↔ ∀ c ∈ I, Y ≤ c.compl :=
  ⟨fun h c g => h.trans (iInf_le _ (⟨c,g⟩ : I)),fun h => le_iInf fun c => h _ c.property⟩

/-- Every consequence which is a complemented constraint is already
forced by a countable disjoint family in the given lower set. -/
theorem avoidAll_refine (small : CountableMeetsAt (⊥ : L)) {I : Set (Clopen L)}
    (lower : IsLowerSet I) (empty : ⊥ ∈ I) {a : Clopen L} (h : avoidAll I ≤ a.compl) :
    ∃ f : ℕ → Clopen L, (∀ i, f i ∈ I) ∧ Pairwise (fun i j => Disjoint (f i) (f j)) ∧
      RegionsCover f a := by
  let F (c : Clopen L) := a.elt ⊓ c.compl
  have g : IsGLB (F '' I) ⊥ := by
    refine ⟨fun _ _ => bot_le,fun y t => ?_⟩
    have w : y ≤ avoidAll I := le_avoidAll.mpr fun c m =>
      (t ⟨c,m,rfl⟩).trans inf_le_right
    exact a.isCompl'.disjoint ((t ⟨⊥,empty,rfl⟩).trans inf_le_left) (w.trans h)
  obtain ⟨T,k,r,p⟩ := small _ g
  obtain ⟨b,e⟩ := (r.insert (F ⊥)).exists_eq_range (Set.insert_nonempty _ _)
  have s : Set.range b ⊆ F '' I := e ▸ Set.insert_subset ⟨⊥,empty,rfl⟩ k
  choose f w eq using fun i => (show ∃ c ∈ I, F c = b i from s (Set.mem_range_self i))
  refine ⟨PartitionSum.refineSeq f a,fun i => lower (PartitionSum.refine_le _ _ _) (w i),
    PartitionSum.refine_pair _ _,PartitionSum.refine_cover _ _ ?_⟩
  intro Y z
  apply a.isCompl'.le_right_iff.mpr
  apply disjoint_iff.mpr
  apply bot_unique
  apply p.2
  intro t m
  obtain ⟨i,rfl⟩ : t ∈ Set.range b := e ▸ Set.mem_insert_of_mem _ m
  rw [← eq]
  exact le_inf inf_le_right (inf_le_left.trans (z i))

end Order
