/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CountablePointClosure
import LocaleLean.Integration.PointMixtures

/-! # Fitted classification from countable zero pieces

For a positive mixture on countably many distinct points, an order of
Boolean zeros isomorphic to the countable subsets of a set forces a
partition description. There is no assumption about the other points.
-/

noncomputable section
namespace CountableRemainder
open Order BoundedJoinIdeal AtomFamily
variable {α ι L : Type*} [Coframe L] {r V : ι → L} {A B : L}
  (b : ComplementedBasis L) (a : ∀ i, IsAtom (r i))
  (f : Independent r) (s : Singles r V) (e : Small α ≃o ↥(zeros r))

theorem point_order (x : α) (z : Small α) :
    (e (one x)).val ≤ (e z).val ↔ x ∈ z.val :=
  (e.le_iff_le (x := one x) (y := z)).trans Set.singleton_subset_iff

include a

theorem small_empty (z : Small α) : (e z).val = ⊥ ↔ z.val = ∅ := by
  let D : zeros r := ⟨⊥,fun i l => (a i).ne_bot (bot_unique l)⟩
  constructor
  · intro t
    exact Set.eq_empty_of_forall_notMem fun x k => by
      have v : e z ≤ e ⟨∅,Set.countable_empty⟩ :=
        (show e z ≤ D from t.le).trans (show D ≤ _ from bot_le)
      exact (show z.val ⊆ ∅ from e.le_iff_le.mp v) k
  intro t
  obtain ⟨p,l⟩ := e.surjective D
  have u : z ≤ p := (show z.val ⊆ p.val from t ▸ Set.empty_subset _)
  exact bot_unique (show e z ≤ D from (e.monotone u).trans_eq l)

theorem old_atom (x : α) : IsAtom (e (one x)).val := by
  refine isAtom_iff_le_of_ge.mpr ⟨fun t => Set.singleton_ne_empty _
    ((small_empty a e _).mp t),fun A n l => ?_⟩
  obtain ⟨z,t⟩ := e.surjective ⟨A,lower r l (e (one x)).property⟩
  have u : (e z).val = A := congrArg Subtype.val t
  have m : z ≤ one x := e.le_iff_le.mp (show e z ≤ e (one x) from u.le.trans l)
  obtain ⟨y,k⟩ := Set.nonempty_iff_ne_empty.mpr fun w => n
    (u.symm.trans ((small_empty a e z).mpr w))
  have i : y = x := m k
  exact ((point_order e x z).mpr (i ▸ k)).trans_eq u

include e in
theorem atomic : IsAtomic L := by
  rw [isAtomic_iff]
  refine fun A => or_iff_not_imp_left.mpr fun n => ?_
  by_cases h : A ∈ zeros r
  · obtain ⟨z,t⟩ := e.surjective ⟨A,h⟩
    have u : (e z).val = A := congrArg Subtype.val t
    obtain ⟨x,k⟩ := Set.nonempty_iff_ne_empty.mpr fun w => n
      (u.symm.trans ((small_empty a e z).mpr w))
    exact ⟨_,old_atom a e x,((point_order e x z).mpr k).trans_eq u⟩
  obtain ⟨i,t⟩ := not_forall_not.mp h
  exact ⟨r i,a i,t⟩

end CountableRemainder
namespace CountableRemainder
open Order BoundedJoinIdeal AtomFamily
open SigmaSublocale (kernel IsFitted openSub)
variable {X ι α : Type*} [SigmaFrame X] {p : ι → Point X}
  (h : IsFitted X) (k : Function.Injective p)
open SigmaValuation.FiniteLaw

include h k in
theorem classify [Countable ι] [Nonempty ι]
    (e : Small α ≃o ↥(zeros (kernel ∘ p))) :
    ∃ u : α → ι, ∃ F : SigmaSublocale X ≃o ClosedPairs (fibers u),
      ∀ A, (F A).val = coordinates e A := by
  have a (i : ι) : IsAtom ((kernel ∘ p) i) := (p i).kernel_atom
  have o := atomic a e
  have f := (independent_iff h k).mpr (fun A _ n => Point.atomic_iff.mp o A n)
  obtain ⟨V,s⟩ := singles (basis_regions X) a f
  exact classification (basis_regions _) a f s e

include h in
theorem mixture {p : ℕ → Point X} (n : Function.Injective p)
    (e : Small α ≃o ↥{A | (pointMix p).price A = 0}) :
    ∃ u : α → ℕ, Nonempty (SigmaSublocale X ≃o ClosedPairs (fibers u)) := by
  have t : {A | (pointMix p).price A = 0} = zeros (kernel ∘ p) :=
    Set.ext fun _ => pointMix_null p
  obtain ⟨j,F,_⟩ := classify h n (e.trans (Set.orderIsoOfEq _ _ t))
  exact ⟨j,⟨F⟩⟩

end CountableRemainder
end
