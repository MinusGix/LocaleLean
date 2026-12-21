/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
module

public import LocaleLean.Integration.CrowdedChoices
public import Mathlib.SetTheory.Ordinal.Basic
public import Mathlib.Order.Zorn

/-! # Meeting all continuum many requirements on a countable space

Take a well-order of minimum order type. At a proper initial segment
the union of the frozen countable sets is smaller than the continuum.
The finite pattern condition survives unions of chains. No assumption
on the cofinality of the continuum is needed.
-/

@[expose] public section

noncomputable section
namespace CrowdedBits
open Cardinal LimitOpens.Independent

variable {r : Index → Index → Prop} {D : Set Decision}

structure Stage (r : Index → Index → Prop) (D : Set Decision) : Prop where
  unique : Set.InjOn Decision.task D
  earlier : ∀ d ∈ D, ∀ S, r S d.task → S ∈ Decision.task '' D
  agree : Agree D
  many : Large (current D) Set.univ

theorem start (r : Index → Index → Prop) : Stage r ∅ := by
  have e : current ∅ = initial := funext fun i => free (by simp [fixed])
  exact ⟨Set.injOn_empty _,by simp,by simp [Agree],e.symm ▸ initial_large⟩

theorem stage_union {c : Set (Set Decision)} (n : c.Nonempty)
    (h : IsChain (· ⊆ ·) c) (s : ∀ E ∈ c, Stage r E) : Stage r (⋃₀ c) := by
  have a : Agree (⋃₀ c) := by
    rintro d ⟨E,u,b⟩ e ⟨F,v,g⟩
    obtain ⟨T,t,k,l⟩ := h.directedOn E u F v
    exact (s T t).agree _ (k b) _ (l g)
  refine ⟨?_,?_,a,?_⟩
  · rintro d ⟨E,u,b⟩ e ⟨F,v,g⟩
    obtain ⟨T,t,k,l⟩ := h.directedOn E u F v
    exact (s T t).unique (k b) (l g)
  · rintro d ⟨E,u,b⟩ S q
    exact Set.image_mono (Set.subset_sUnion_of_mem u) ((s E u).earlier _ b S q)
  intro F f p
  obtain ⟨E,u,b⟩ := finite_stage n h f
  have e (i) (m : i ∈ F) : current (⋃₀ c) i = current E i := by
    by_cases z : i ∈ fixed (⋃₀ c)
    · exact (persistent (s E u).agree a (Set.subset_sUnion_of_mem u) (b i m z)).symm
    have l : i ∉ fixed E := by
      rintro ⟨d,k,t⟩
      exact z ⟨d,⟨E,u,k⟩,t⟩
    rw [free z,free l]
  rw [cell_eq e]
  exact (s E u).many F f p

variable [IsWellOrder Index r]

theorem Stage.spare (g : Stage r D) (o : (#Index).ord = Ordinal.type r)
    {S : Index} (n : S ∉ Decision.task '' D) :
    ∃ e : ℕ ↪ Index, ∀ i ∈ fixed D, i ∉ Set.range e := by
  have l (d : D) : r d.val.task S := by
    rcases trichotomous (r := r) d.val.task S with k|k|k
    · exact k
    · exact (n ⟨d.val,d.property,k⟩).elim
    exact (n (g.earlier _ d.property _ k)).elim
  let j (d : D) : {U // r U S} := ⟨d.val.task,l d⟩
  have inj : Function.Injective j := fun d e h =>
    Subtype.ext (g.unique d.property e.property (congrArg Subtype.val h))
  have c : #D < 𝔠 := by
    have b := card_typein_lt S o
    rw [Ordinal.card_typein] at b
    exact (mk_le_of_injective inj).trans_lt (b.trans_eq mk_set_nat)
  have t : fixed D ⊆ ⋃ d : D, d.val.used := by
    rintro i ⟨d,k,h⟩
    exact Set.mem_iUnion.mpr ⟨⟨d,k⟩,h⟩
  have m := (mk_le_mk_of_subset t).trans_lt
    (small_union (fun d : D => d.val.used) (fun d => d.val.small) c)
  obtain ⟨u⟩ := outside m
  let e := (Infinite.natEmbedding Index).trans u
  refine ⟨e.trans (Function.Embedding.subtype _),?_⟩
  rintro _ v ⟨a,rfl⟩
  exact (e a).property v

theorem Stage.finished (g : Maximal (Stage r) D) (o : (#Index).ord = Ordinal.type r)
    (S : Index) : S ∈ Decision.task '' D := by
  induction S using (IsWellOrder.wf (r := r)).induction with
  | h S ih =>
    by_contra n
    obtain ⟨e,m⟩ := g.1.spare o n
    obtain ⟨d,t,u,f,l⟩ := decide_set g.1.many S e
    have k := after_insert g.1.agree (d := d) (fun i b => l i (m i b)) f
    have h : Stage r (insert d D) := by
      refine ⟨?_,?_,k.1,k.2.symm ▸ u⟩
      · rintro a (rfl|a) b (rfl|b) v
        · rfl
        · exact (n ⟨_,b,v.symm.trans t⟩).elim
        · exact (n ⟨_,a,v.trans t⟩).elim
        exact g.1.unique a b v
      rintro a (rfl|b) T w
      · exact Set.image_mono (Set.subset_insert _ _) (ih T (t ▸ w))
      exact Set.image_mono (Set.subset_insert _ _) (g.1.earlier _ b T w)
    exact n ⟨d,g.2 h (Set.subset_insert _ _) (Set.mem_insert _ _),t⟩

theorem family : ∃ A : Family, Large A Set.univ ∧ ∀ S, Settled A S := by
  obtain ⟨R,w,o⟩ := exists_ord_eq Index
  obtain ⟨E,g⟩ : ∃ E, Maximal (Stage R) E := by
    apply zorn_subset_nonempty {D | Stage R D} _ ∅ (start R) |>.imp
    · exact fun _ h => h.2
    intro c s h n
    exact ⟨⋃₀ c,stage_union n h (fun _ k => s k),fun _ => Set.subset_sUnion_of_mem⟩
  refine ⟨current E,g.1.many,fun S => ?_⟩
  obtain ⟨d,m,rfl⟩ := Stage.finished g o S
  exact d.valid _ (recorded g.1.agree m)

end CrowdedBits
end
