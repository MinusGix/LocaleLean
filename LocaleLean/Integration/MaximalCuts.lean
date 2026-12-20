/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CutSpectrum
import LocaleLean.Integration.RegularMeets
import Mathlib.Order.Zorn

/-! # Maximal relative families of complemented cuts

Maximality in the lower interval is equivalent to covering by a join.
The residual part can still be nonzero. No infinite distributive law
for intersections over joins is assumed.
-/

open Order LocaleLean.Integration
noncomputable section
namespace Order
variable {L M : Type*} [Coframe L] [Coframe M] {A B : L} {F : L → M}
variable {ι τ : Type*} {Y : L}
namespace CutFamily
variable (f : CutFamily Y ι)

theorem disjoint_rest (i : ι) : Disjoint f.rest (f.piece i) :=
  (f.test i).isCompl'.symm.disjoint.mono (f.misses i) inf_le_right

theorem strict [Nonempty ι] : f.rest < Y := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact lt_of_le_not_ge f.rest_le fun h => f.nonzero i
    (disjoint_self.mp ((f.disjoint_rest i).mono_left (inf_le_left.trans h)))

theorem test_injective : Function.Injective f.test := by
  intro i j h
  by_contra n
  have k := f.pair n
  dsimp at k
  rw [h] at k
  exact f.nonzero j (disjoint_self.mp k)

theorem avoid (Z : L) (l : Z ≤ Y) :
    Z ≤ f.rest ↔ ∀ i, Disjoint Z (f.piece i) := by
  refine ⟨fun h i => (f.disjoint_rest i).mono_left h,fun h =>
    le_inf l (le_iInf fun i => (f.test i).isCompl'.le_right_iff.mpr ?_)⟩
  exact fun _ u v => h i u (le_inf (u.trans l) v)

theorem cover_iff : RareAt Y f.rest ↔ (⨆ i, f.piece i) = Y := by
  constructor
  · intro r
    refine le_antisymm (iSup_le fun _ => inf_le_left) (r _ ?_)
    rw [sup_comm,rest,sup_inf_left,sup_iInf_eq]
    exact le_inf le_sup_right (le_iInf fun i =>
      (f.test i).isCompl'.le_sup_right_iff_inf_left_le.mpr (le_iSup f.piece i))
  intro e V h
  rw [← e]
  apply iSup_le
  intro i
  rw [sup_comm] at h
  exact (f.test i).isCompl'.inf_left_le_of_le_sup_right
    (h.trans (sup_le_sup le_rfl (f.misses i)))

theorem failure (r : RareAt Y f.rest) (n : f.rest ≠ ⊥) :
    (⨆ i, f.rest ⊓ f.piece i) < f.rest ⊓ ⨆ i, f.piece i := by
  rw [f.cover_iff.mp r,inf_eq_left.mpr f.rest_le]
  have k : (⨆ i, f.rest ⊓ f.piece i) = ⊥ :=
    bot_unique (iSup_le fun i => (f.disjoint_rest i).eq_bot.le)
  rw [k]
  exact bot_lt_iff_ne_bot.mpr n

theorem rare_reindex (r : RareAt Y f.rest) {k : τ ↪ ι}
    (m : Function.Surjective k) : RareAt Y (f.reindex k).rest := by
  apply r.down
  refine le_inf inf_le_left (le_iInf fun i => ?_)
  obtain ⟨j,rfl⟩ := m i
  exact (f.reindex k).misses j

/-- Extend a relative antichain to one whose join is the whole region. -/
theorem complete (b : ComplementedBasis L) (P : Set (Clopen L))
    (p : ∀ i, f.test i ∈ P)
    (hit : ∀ a : Clopen L, Y ⊓ a.elt ≠ ⊥ →
      ∃ c ∈ P, Y ⊓ c.elt ≠ ⊥ ∧ Y ⊓ c.elt ≤ Y ⊓ a.elt) :
    ∃ (s : Set (Clopen L)) (g : CutFamily Y s),
      Set.range f.test ⊆ s ∧ s ⊆ P ∧ RareAt Y g.rest ∧ ∀ i, g.test i = i.val := by
  let R (a d : Clopen L) := Disjoint (Y ⊓ a.elt) (Y ⊓ d.elt)
  let S : Set (Set (Clopen L)) :=
    {s | (∀ a ∈ s, a ∈ P ∧ Y ⊓ a.elt ≠ ⊥) ∧ s.Pairwise R}
  have v : Set.range f.test ∈ S := by
    refine ⟨?_,?_⟩
    · rintro _ ⟨i,rfl⟩
      exact ⟨p i,f.nonzero _⟩
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ n
    exact f.pair (ne_of_apply_ne _ n)
  have h : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ u ∈ S, ∀ s ∈ c, s ⊆ u := by
    intro c l k _
    refine ⟨⋃₀ c,⟨?_,(Set.pairwise_sUnion k.directedOn).mpr fun _ p => (l p).2⟩,
      fun _ t => Set.subset_sUnion_of_mem t⟩
    rintro a ⟨s,u,w⟩
    exact (l u).1 a w
  obtain ⟨s,m,w⟩ := zorn_subset_nonempty S h _ v
  let g : CutFamily Y s := ⟨Subtype.val,fun i => (w.1.1 _ i.property).2,
    fun i j n => w.1.2 i.property j.property (Subtype.val_injective.ne n)⟩
  refine ⟨s,g,m,fun _ h => (w.1.1 _ h).1,(rareAt_iff_noCut b).mpr ?_,fun _ => rfl⟩
  rintro ⟨A,⟨D,v⟩,l,n⟩
  obtain ⟨a,j,t,k⟩ := hit ⟨_,_,v⟩ n
  have d (i) := (g.avoid _ inf_le_left).mp (k.trans l) i
  have u : insert a s ∈ S := by
    refine ⟨Set.forall_mem_insert.mpr ⟨⟨j,t⟩,w.1.1⟩,Set.pairwise_insert_of_symm.mpr
      ⟨w.1.2,fun z p _ => d ⟨z,p⟩⟩⟩
  have i : a ∈ s := w.2 u (Set.subset_insert a s) (Set.mem_insert _ _)
  exact t (disjoint_self.mp (d ⟨a,i⟩))

theorem enlarge (b : ComplementedBasis L) :
    ∃ (s : Set (Clopen L)) (g : CutFamily Y s),
      Set.range f.test ⊆ s ∧ RareAt Y g.rest ∧ ∀ i, g.test i = i.val := by
  obtain ⟨s,g,m,_,r,k⟩ := f.complete b Set.univ (fun _ => trivial)
    fun a n => ⟨a,trivial,n,le_rfl⟩
  exact ⟨s,g,m,r,k⟩

end CutFamily
end Order
end
