/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PartitionHom
import LocaleLean.Integration.BandMarks

/-! # Partitions visible to all finite laws

Besides subjoins in the complemented order, test the full sum in
the band algebra. This is automatic when every finite law admits a
cocontinuous extension. It suffices to test partitions of one.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
variable {X : Type*} [SigmaFrame X]
  {μ ν ρ τ : FiniteLaw X} {A B : SigmaSublocale X}
open LocaleLean.Integration Order
namespace Band
variable {Y : Type*} [SigmaFrame Y] {a b : Clopen (SigmaSublocale X)}
  {g : CompleteLatticeHom (Band Y) (Band X)}
local notation "C" => Clopen (SigmaSublocale X)

theorem mark_sum (u : UniversalExtension X) {w : ℕ → C} (h : IsLUB (Set.range w) a) :
    mark X a = ⨆ i, mark X (w i) := by
  have t : a.elt = σSup (fun i => (w i).elt) := by
    refine le_antisymm (basis_regions X _ _ ?_) (σSup_le _ _ fun i => h.1 (Set.mem_range_self i))
    rintro c ⟨d,k⟩ l
    change a ≤ (⟨c,d,k⟩ : C)
    apply h.2
    rintro _ ⟨i,rfl⟩
    exact (le_σSup (fun j => (w j).elt) i).trans l
  rw [mark_apply,t,(universal_iff_countable.mp u)]
  rfl

theorem reflects_iff (u : UniversalExtension X) :
    ReflectsPartitions X ↔ PartitionSound (SigmaSublocale X) :=
  ⟨fun h _ _ p => h p (mark_sum u p.lub),fun h _ _ p _ => h p⟩

variable {w : ℕ → Clopen (SigmaSublocale X)}

structure FullPartition (w : ℕ → C) : Prop where
  pair : Pairwise fun i j => Disjoint (w i) (w j)
  full : (⨆ i, mark X (w i)) = ⊤
  marked : ∀ S : Set ℕ, partialJoin (mark X ∘ w) S ∈ marks X

theorem FullPartition.sum (p : FullPartition w) (f : Band.Separates X) :
    PartitionSum w ⊤ := by
  have l : mark X ⊤ = ⨆ i ∈ (Set.univ : Set ℕ), mark X (w i) := by
    simp [p.full]
  refine ⟨p.pair,by simpa only [Set.image_univ] using mark_lub f (w := w) l,fun S => ?_⟩
  obtain ⟨v,k⟩ := p.marked S
  exact ⟨v,mark_lub f k⟩

def prepend (a : C) (w : ℕ → C) : ℕ → C
  | 0 => aᶜ
  | n+1 => w n

theorem prepend_full (p : PartitionSum w a) (t : mark X a = ⨆ i, mark X (w i)) :
    FullPartition (prepend a w) := by
  have s (i) : Disjoint (w i) aᶜ :=
    isCompl_compl.disjoint.mono_left (p.lub.1 (Set.mem_range_self i))
  refine ⟨?_,?_,fun S => ?_⟩
  · rintro (_|i) (_|j) h
    · exact (h rfl).elim
    · exact (s j).symm
    · exact s i
    exact p.pair (fun e => h (congrArg Nat.succ e))
  · apply top_unique
    rw [← show mark X a ⊔ (mark X a)ᶜ = ⊤ from sup_compl_eq_top]
    apply sup_le
    · rw [t]
      exact iSup_le fun i => le_iSup (fun j => mark X (prepend a w j)) (i+1)
    rw [← map_compl']
    exact le_iSup (fun j => mark X (prepend a w j)) 0
  obtain ⟨v,e⟩ := p.partial_image (m := mark X) t (Nat.succ ⁻¹' S)
  let y := partialJoin (mark X ∘ prepend a w) S
  have r (i) (k : i ∈ S) : mark X (prepend a w i) ≤ y :=
    le_iSup₂_of_le i k le_rfl
  have l : mark X v ≤ y := by
    rw [e]
    exact partialJoin_le.mpr fun i h => r (i+1) h
  by_cases k : 0 ∈ S
  · refine ⟨aᶜ ⊔ v,?_⟩
    rw [SupHomClass.map_sup]
    refine le_antisymm (sup_le (r 0 k) l) (partialJoin_le.mpr ?_)
    rintro (_|i) h
    · exact le_sup_left
    exact le_sup_of_le_right ((partialJoin_le.mp e.ge i h))
  refine ⟨v,le_antisymm l (partialJoin_le.mpr ?_)⟩
  rintro (_|i) h
  · exact (k h).elim
  exact partialJoin_le.mp e.ge i h

theorem trim (p : PartitionSum w a) (h : RegionsCover (prepend a w) ⊤) :
    RegionsCover w a := by
  intro Y
  refine ⟨fun l i => l.trans (show aᶜ ≤ (w i)ᶜ from compl_le_compl_iff_le.mpr
    (p.lub.1 (Set.mem_range_self i))),fun k => a.isCompl'.le_right_iff.mpr ?_⟩
  rw [disjoint_iff]
  apply bot_unique
  change Y ⊓ a.elt ≤ (⊤ : C).compl
  apply (h _).mpr
  rintro (_|i)
  · exact inf_le_right
  exact inf_le_left.trans (k i)

theorem reflects_iff_top (f : Band.Separates X) : ReflectsPartitions X ↔
    ∀ w : ℕ → C, FullPartition w → RegionsCover w ⊤ :=
  ⟨fun t _ k => t (k.sum f) ((TopHomClass.map_top _).trans k.full.symm),
    fun t _ _ p e => trim p (t _ (prepend_full p e))⟩

end Band
end SigmaValuation.FiniteLaw
end
