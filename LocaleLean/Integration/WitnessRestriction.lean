/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.IntrinsicGDelta

/-! # Countable meet witnesses on upper intervals

If joining with the new bottom is possible, a witness on the
upper interval descends to the original order by subtraction.
This also works on the null pieces, where arbitrary joins
need not exist.
-/

namespace Order.HasCountableMeetWitness
variable {P R : Type*} [PartialOrder P] [PartialOrder R] {p : P}

theorem of_map (f : P → R) (m : Monotone f) (h : HasCountableMeetWitness (f p))
    (d : ∀ x, f x ≤ f p → x ≤ p)
    (w : ∀ y, ¬ y ≤ f p → ∃ x, ¬ x ≤ p ∧ ∀ z, y ≤ f z → x ≤ z) :
    HasCountableMeetWitness p := by
  intro S a b
  have l : ∀ y ∈ lowerBounds (f '' S), y ≤ f p := by
    intro y k
    by_contra n
    obtain ⟨x,g,t⟩ := w y n
    exact g (b x fun z i => t z (k (Set.mem_image_of_mem f i)))
  obtain ⟨T,c,ne,ct,e⟩ := h _ (a.image f) l
  choose g u v using fun z : T => c z.property
  have := ct.to_subtype
  refine ⟨Set.range g,Set.range_subset_iff.mpr u,?_,Set.countable_range g,?_⟩
  · obtain ⟨y,j⟩ := ne
    exact ⟨_,Set.mem_range_self (f := g) ⟨y,j⟩⟩
  intro x k
  apply d
  apply e
  intro r j
  exact (m (k (Set.mem_range_self (f := g) ⟨r,j⟩))).trans (v _).le

variable {L : Type*} [Coframe L] {a : L}

theorem of_ici {z : Set.Ici a} (h : HasCountableMeetWitness z) :
    HasCountableMeetWitness z.val := by
  let f : L → Set.Ici a := fun x => ⟨a ⊔ x,le_sup_left⟩
  have eq : f z.val = z := Subtype.ext (sup_eq_right.mpr z.property)
  apply of_map (p := z.val) f (fun _ _ l => sup_le_sup le_rfl l) (by rwa [eq])
  · exact fun _ l => le_sup_right.trans (l.trans eq.le)
  intro y k
  refine ⟨y.val \ a,?_,fun _ l => sdiff_le_iff.mpr l⟩
  exact fun l => k (sdiff_le_iff.mp l : y.val ≤ (f z.val).val)

theorem of_ici_lower {S : Set L} (l : IsLowerSet S) {x : S}
    (j : ∀ y : S, x.val ⊔ y.val ∈ S) {z : Set.Ici x} (h : HasCountableMeetWitness z) :
    HasCountableMeetWitness z.val := by
  let f : S → Set.Ici x := fun y => ⟨⟨x.val ⊔ y.val,j y⟩,show x.val ≤ _ from le_sup_left⟩
  have eq : f z.val = z := Subtype.ext (Subtype.ext (sup_eq_right.mpr z.property))
  apply of_map (p := z.val) f (fun a b k => sup_le_sup (le_refl x.val)
    (show a.val ≤ b.val from k)) (by rwa [eq])
  · intro y k
    exact (show y.val ≤ (f y).val.val from le_sup_right).trans
      (show (f y).val.val ≤ z.val.val from k.trans eq.le)
  intro y k
  refine ⟨⟨y.val.val \ x.val,l sdiff_le y.val.property⟩,?_,fun _ v => sdiff_le_iff.mpr v⟩
  exact fun v => k (sdiff_le_iff.mp v : y.val.val ≤ (f z.val).val.val)

theorem dual (h : HasCountableMeetWitness a) :
    Frame.IsLindelofElem (OrderDual.toDual a) := by
  intro S k
  let T : Set L := S
  rcases T.eq_empty_or_nonempty with l|r
  · exact ⟨S,Set.Subset.rfl,(show T.Countable by rw [l]; exact Set.countable_empty),k⟩
  obtain ⟨V,b,_,c,e⟩ := h T r fun _ m =>
    (le_sInf m).trans (show sInf T ≤ a from k)
  exact ⟨V,b,c,e _ (isGLB_sInf V).1⟩

theorem of_dual (h : Frame.IsLindelofElem (OrderDual.toDual a)) :
    HasCountableMeetWitness a := by
  rintro S ⟨x,j⟩ k
  obtain ⟨T,b,c,l⟩ := h (show Set Lᵒᵈ from S) (k _ (isGLB_sInf _).1)
  let V : Set L := T
  exact ⟨insert x V,Set.insert_subset j b,Set.insert_nonempty _ _,
    (show V.Countable from c).insert x,fun _ m =>
      (le_sInf fun _ v => m (Set.mem_insert_of_mem _ v)).trans (show sInf V ≤ a from l)⟩

end Order.HasCountableMeetWitness


open Order SigmaValuation SigmaSublocale

namespace Order.HasCountableMeetWitness
variable {L : Type*} [Coframe L]

theorem ici {a : L} {z : Set.Ici a} (h : HasCountableMeetWitness z.val) :
    HasCountableMeetWitness z := by
  apply of_map Subtype.val (fun _ _ k => k) h (fun _ k => k)
  intro y k
  refine ⟨⟨a ⊔ y,le_sup_left⟩,fun l => k (le_sup_right.trans l),fun u l => sup_le u.property l⟩

theorem ici_lower {S : Set L} {x : S} (j : ∀ y : S, x.val ⊔ y.val ∈ S)
    {z : Set.Ici x} (h : HasCountableMeetWitness z.val) : HasCountableMeetWitness z := by
  apply of_map Subtype.val (fun _ _ k => k) h (fun _ k => k)
  intro y k
  refine ⟨⟨⟨_,j y⟩,show x.val ≤ x.val ⊔ y.val from le_sup_left⟩,?_,?_⟩
  · exact fun l => k (show y.val ≤ z.val.val from le_sup_right.trans l)
  intro u l
  exact (show x.val ⊔ y.val ≤ u.val.val from sup_le u.property l)

end Order.HasCountableMeetWitness

namespace SigmaValuation
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X}

theorem join_null (p q : μ.nullPieces) : p.val ⊔ q.val ∈ μ.nullPieces := by
  rw [← _root_.sSup_pair]
  apply μ.nullPieces_closed _ _ (Set.toFinite _).countable
  rintro x (rfl|h)
  · exact p.property
  rw [Set.mem_singleton_iff.mp h]
  exact q.property

theorem witness_ici (p : μ.nullPieces) (z : Set.Ici p) :
    HasCountableMeetWitness z ↔ HasCountableMeetWitness z.val :=
  ⟨HasCountableMeetWitness.of_ici_lower μ.nullPieces_lower (join_null p),
    HasCountableMeetWitness.ici_lower (join_null p)⟩

theorem ici_nulls_necessary {Y : Type*} [SigmaFrame Y] {ν : SigmaValuation Y}
    (p : μ.nullPieces) (e : Set.Ici p ≃o ↥ν.nullPieces) :
    HasCountableMeetWitness p := by
  let t : Set.Ici p := ⟨p,le_refl p⟩
  have b : (e t).val = ⊥ := by
    let u : ν.nullPieces := ⟨⊥,ν.outerSub_bot⟩
    exact bot_unique (show e t ≤ u from e.le_symm_apply.mp (e.symm u).property)
  have w := (null_lindelof_iff (e t)).mp (by rw [b]; exact isLindelof_sigmaSublocale_dual)
  exact (witness_ici p t).mp (by simpa using w.map e.symm)

end SigmaValuation
