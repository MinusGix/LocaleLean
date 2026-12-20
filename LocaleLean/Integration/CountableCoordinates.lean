/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.SmallIdeals

/-! # Region coordinates over the order of countable sets

An independent family of omitted atoms labels subsets of the old
atoms. A region may omit a point exactly when it meets that point's
subset in only countably many old atoms.
-/

noncomputable section
namespace CountableRemainder
open Order BoundedJoinIdeal AtomFamily
variable {α ι L : Type*} [Coframe L] {r V : ι → L} {A B : L}
  (b : ComplementedBasis L) (a : ∀ i, IsAtom (r i))
  (f : Independent r) (s : Singles r V) (e : Small α ≃o ↥(zeros r))

def oldSet (e : Small α ≃o ↥(zeros r)) (A : L) :=
  (sets e).symm (trace (lower r) A)

theorem sets_old (A : L) : sets e (oldSet e A) = trace (lower r) A :=
  (sets e).apply_symm_apply _

theorem old_mem (x : α) : x ∈ oldSet e A ↔ (e (one x)).val ≤ A := by
  rw [← Set.singleton_subset_iff]
  change (one x).val ≤ oldSet e A ↔ _
  rw [← (sets e).le_iff_le,small_principal,sets_old,principal_le_iff]
  rfl

theorem old_piece (z : Small α) : oldSet e (e z).val = z.val := by
  apply (sets e).injective
  rw [sets_old,small_principal]
  rfl

theorem old_inf (A B : L) : oldSet e (A ⊓ B) = oldSet e A ∩ oldSet e B := by
  ext x
  simp only [Set.mem_inter_iff,old_mem,le_inf_iff]

theorem old_mono : Monotone (oldSet e) := fun _ _ l =>
  (sets e).symm.monotone ((trace_coframe (lower r)).mono l)

theorem countable_old (h : A ∈ zeros r) : (oldSet e A).Countable := by
  obtain ⟨p,t⟩ := e.surjective ⟨A,h⟩
  have k := old_piece e p
  rw [t] at k
  exact (show oldSet e A = p.val from k).symm ▸ p.property

abbrev ClosedPairs (C : ι → Set α) :=
  {z : Set α × Set ι // ∀ i ∉ z.2, (z.1 ∩ C i).Countable}

def cells (e : Small α ≃o ↥(zeros r)) (V : ι → L) (i : ι) := oldSet e (V i)

theorem countable_cut (D : Set α) (i : ι) :
    (D ∩ cells e V i).Countable ↔ ∃ p, principal p = sets e D ⊓ labels r V i := by
  rw [← small_iff e]
  change (∃ p, principal p = sets e (D ⊓ oldSet e (V i))) ↔ _
  rw [(sets e).map_inf,sets_old]
  rfl

def coordinates (e : Small α ≃o ↥(zeros r)) (A : L) := (oldSet e A,present r A)

include b a in
theorem order_iff : coordinates e A ≤ coordinates e B ↔ A ≤ B := by
  change oldSet e A ≤ oldSet e B ∧ present r A ≤ present r B ↔ A ≤ B
  rw [← (sets e).le_iff_le,sets_old,sets_old]
  exact read_le b a

include b a f s
theorem possible (D : Set α) (S : Set ι) :
    (∃ A, coordinates e A = (D,S)) ↔ ∀ i ∉ S, (D ∩ cells e V i).Countable := by
  have aux (A) : coordinates e A = (D,S) ↔ read r A = (sets e D,S) := by
    simp only [coordinates,AtomFamily.read,Prod.mk.injEq,oldSet,(sets e).symm_apply_eq]
  simp only [aux]
  rw [pair b a f s]
  refine ⟨fun k i t => (countable_cut _ _ _).mpr (by_contra fun n => t (k n)),
    fun k i n => by_contra fun t => n ((countable_cut _ _ _).mp (k i t))⟩

def closed : L ≃o ClosedPairs (cells e V) :=
  OrderIso.ofSurjective (f := {
    toFun A := ⟨coordinates e A,(possible b a f s e _ _).mp ⟨A,rfl⟩⟩
    inj' := fun _ _ h => le_antisymm ((order_iff b a e).mp h.le) ((order_iff b a e).mp h.ge)
    map_rel_iff' := order_iff b a e }) (by
      rintro ⟨⟨D,S⟩,k⟩
      obtain ⟨A,m⟩ := (possible b a f s e D S).mpr k
      exact ⟨A,Subtype.ext m⟩)

end CountableRemainder
end
