/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PartitionImages

/-! # A disjoint cover of one defines a complete homomorphism from a powerset

If a Boolean map into a complete algebra preserves the full join of
a partition sum, every partial join of the images belongs to its range.
-/

namespace Order
variable {ι : Type*} {C B : Type*} [BooleanAlgebra C] [CompleteBooleanAlgebra B]
  {f : ι → B} {m : BoundedLatticeHom C B} {w : ℕ → C} {a : C}
noncomputable section

def partialJoin (f : ι → B) (S : Set ι) : B := ⨆ i ∈ S, f i

theorem partialJoin_le {S : Set ι} {b : B} :
    partialJoin f S ≤ b ↔ ∀ i ∈ S, f i ≤ b := iSup₂_le_iff

theorem partialJoin_sSup (f : ι → B) (T : Set (Set ι)) :
    partialJoin f (sSup T) = sSup (partialJoin f '' T) := by
  refine le_antisymm (partialJoin_le.mpr ?_) (sSup_le ?_)
  · rintro i ⟨S,k,t⟩
    exact (partialJoin_le.mp le_rfl i t).trans (le_sSup (Set.mem_image_of_mem _ k))
  rintro _ ⟨S,k,rfl⟩
  exact partialJoin_le.mpr fun i t => partialJoin_le.mp le_rfl i (Set.subset_sUnion_of_mem k t)

theorem partialJoin_compl (d : Pairwise fun i j => Disjoint (f i) (f j))
    (t : iSup f = ⊤) (S : Set ι) : partialJoin f Sᶜ = (partialJoin f S)ᶜ := by
  apply IsCompl.eq_compl
  constructor
  · unfold partialJoin
    exact iSup₂_disjoint_iff.mpr fun i k => disjoint_iSup₂_iff.mpr fun j h =>
      d (fun e => k (e.symm ▸ h))
  apply codisjoint_iff.mpr
  apply top_unique
  rw [← t]
  refine iSup_le fun i => ?_
  by_cases h : i ∈ S
  · exact le_sup_of_le_right (partialJoin_le.mp le_rfl i h)
  exact le_sup_of_le_left (partialJoin_le.mp le_rfl i h)

def partitionHom (d : Pairwise fun i j => Disjoint (f i) (f j)) (t : iSup f = ⊤) :
    CompleteLatticeHom (Set ι) B where
  toFun := partialJoin f
  map_sSup' := partialJoin_sSup _
  map_sInf' T := by
    apply compl_injective
    rw [← partialJoin_compl d t,compl_sInf,← sSup_image,partialJoin_sSup,compl_sInf,
      iSup_image,sSup_image]
    rw [iSup_image]
    simp only [partialJoin_compl d t]

theorem partitionHom_single (d : Pairwise fun i j => Disjoint (f i) (f j))
    (t : iSup f = ⊤) (i : ι) : partitionHom d t {i} = f i := by
  change partialJoin f {i} = _
  simp [partialJoin]

theorem PartitionSum.partial_image (h : PartitionSum w a)
    (k : m a = ⨆ i, m (w i)) (S : Set ℕ) :
    partialJoin (m ∘ w) S ∈ Set.range m := by
  obtain ⟨v,s,t⟩ := h.separate S
  refine ⟨a ⊓ v,le_antisymm ?_ (partialJoin_le.mpr fun i b => ?_)⟩
  · rw [map_inf,k,iSup_inf_eq]
    refine iSup_le fun j => ?_
    by_cases b : j ∈ S
    · exact inf_le_left.trans (le_iSup₂_of_le j b le_rfl)
    have z : m (w j) ≤ (m v)ᶜ := (OrderHomClass.mono m (t j b)).trans_eq (map_compl' _ _)
    exact (le_compl_iff_disjoint_right.mp z).le_bot.trans bot_le
  exact OrderHomClass.mono m (le_inf (h.lub.1 (Set.mem_range_self i)) (s i b))

end
end Order
