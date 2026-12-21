/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CountableHitTests
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! # Two cardinal characteristics of families of infinite sets

The reaping number is unchanged if the splitter only has to take
both colours on each row. One adds countably many tails per row.
A base for a free ultrafilter has this stronger obstruction.
-/

open Cardinal Set Filter
noncomputable section
namespace PartitionCardinal

/-- Every two-colouring leaves some row constant. -/
def Monochrome (F : Set (Set ℕ)) : Prop :=
  (∀ s ∈ F, s.Infinite) ∧ ∀ S : Set ℕ, ∃ s ∈ F, s ⊆ S ∨ s ⊆ Sᶜ

/-- Every two-colouring leaves some row eventually constant. -/
def Reaps (F : Set (Set ℕ)) : Prop :=
  (∀ s ∈ F, s.Infinite) ∧ ∀ S : Set ℕ, ∃ s ∈ F, (s \ S).Finite ∨ (s ∩ S).Finite

/-- Exact containment, as opposed to almost containment. -/
def Base (u : Ultrafilter ℕ) (F : Set (Set ℕ)) : Prop :=
  ∀ S : Set ℕ, S ∈ u ↔ ∃ s ∈ F, s ⊆ S

def FreeBase (F : Set (Set ℕ)) : Prop :=
  ∃ u : Ultrafilter ℕ, (u : Filter ℕ) ≤ cofinite ∧ Base u F

def reapingNumber := sInf {κ : Cardinal.{0} | ∃ F, Reaps F ∧ #F = κ}
def ultrafilterNumber := sInf {κ : Cardinal.{0} | ∃ F, FreeBase F ∧ #F = κ}

variable {F : Set (Set ℕ)}

theorem Monochrome.reaps (m : Monochrome F) : Reaps F := by
  refine ⟨m.1,fun S => ?_⟩
  obtain ⟨s,h,p|p⟩ := m.2 S
  · exact ⟨s,h,Or.inl ((sdiff_eq_empty.mpr p).symm ▸ finite_empty)⟩
  exact ⟨s,h,Or.inr ((subset_compl_iff_disjoint_right.mp p).inter_eq.symm ▸ finite_empty)⟩

theorem FreeBase.monochrome (b : FreeBase F) : Monochrome F := by
  obtain ⟨u,e,m⟩ := b
  refine ⟨fun s h k => ?_,fun S => ?_⟩
  · have a : sᶜ ∈ u := e (mem_cofinite.mpr (by simpa using k))
    exact Ultrafilter.compl_mem_iff_notMem.mp a ((m s).mpr ⟨s,h,Subset.rfl⟩)
  rcases u.mem_or_compl_mem S with k|k
  · obtain ⟨s,h,g⟩ := (m S).mp k
    exact ⟨s,h,Or.inl g⟩
  obtain ⟨s,h,g⟩ := (m _).mp k
  exact ⟨s,h,Or.inr g⟩

theorem some_base : ∃ F, FreeBase F := by
  refine ⟨{S | S ∈ hyperfilter ℕ},hyperfilter ℕ,hyperfilter_le_cofinite,fun S => ?_⟩
  exact ⟨fun g => ⟨S,g,Subset.rfl⟩,by rintro ⟨s,k,m⟩; exact mem_of_superset k m⟩

theorem attains_ultrafilter : ∃ F, FreeBase F ∧ #F = ultrafilterNumber := by
  apply csInf_mem (s := {κ : Cardinal.{0} | ∃ F, FreeBase F ∧ #F = κ})
  obtain ⟨F,h⟩ := some_base
  exact ⟨_,F,h,rfl⟩

theorem attains_reaping : ∃ F, Reaps F ∧ #F = reapingNumber := by
  apply csInf_mem (s := {κ : Cardinal.{0} | ∃ F, Reaps F ∧ #F = κ})
  obtain ⟨F,h⟩ := some_base
  exact ⟨_,F,h.monochrome.reaps,rfl⟩

theorem Reaps.bound (m : Reaps F) : reapingNumber ≤ #F :=
  csInf_le (OrderBot.bddBelow _) ⟨F,m,rfl⟩

theorem FreeBase.bound (m : FreeBase F) : ultrafilterNumber ≤ #F :=
  csInf_le (OrderBot.bddBelow _) ⟨F,m,rfl⟩

theorem reaping_le_ultrafilter : reapingNumber ≤ ultrafilterNumber := by
  obtain ⟨F,h,e⟩ := attains_ultrafilter
  exact h.monochrome.reaps.bound.trans_eq e

theorem ultrafilter_le_continuum : ultrafilterNumber ≤ 𝔠 := by
  obtain ⟨F,h⟩ := some_base
  exact h.bound.trans ((mk_set_le F).trans_eq mk_set_nat)

theorem Monochrome.uncountable (h : Monochrome F) : ℵ₀ < #F := by
  obtain ⟨s,k,_⟩ := h.2 ∅
  by_contra! e
  obtain ⟨f,rfl⟩ := (le_aleph0_iff_set_countable.mp e).exists_eq_range ⟨s,k⟩
  have d (i n : ℕ) : ∃ j ≥ n, j ∈ f i := by
    obtain ⟨j,m,l⟩ := (h.1 _ (mem_range_self i)).exists_gt n
    exact ⟨j,l.le,m⟩
  obtain ⟨S,p⟩ := Order.split_infinite_rows _ d
  obtain ⟨_,⟨i,rfl⟩,l|l⟩ := h.2 S
  · obtain ⟨j,x,y⟩ := (p i).2
    exact x (l y)
  obtain ⟨j,x,y⟩ := (p i).1
  exact l y x

def tails (F : Set (Set ℕ)) := range (fun z : F × ℕ => z.1.val \ Iic z.2)

theorem Reaps.tails (h : Reaps F) : Monochrome (PartitionCardinal.tails F) := by
  refine ⟨?_,fun S => ?_⟩
  · rintro _ ⟨⟨s,n⟩,rfl⟩
    exact (h.1 _ s.property).sdiff (finite_Iic n)
  obtain ⟨s,m,g|g⟩ := h.2 S
  · obtain ⟨n,k⟩ := g.bddAbove
    refine ⟨_,mem_range_self (⟨s,m⟩,n),Or.inl (fun i p => ?_)⟩
    exact Classical.byContradiction fun z => p.2 (k (show i ∈ s \ S from ⟨p.1,z⟩))
  obtain ⟨n,k⟩ := g.bddAbove
  exact ⟨_,mem_range_self (⟨s,m⟩,n),Or.inr fun i p z =>
    p.2 (k (show i ∈ s ∩ S from ⟨p.1,z⟩))⟩

theorem tails_bound (F : Set (Set ℕ)) : #(tails F) ≤ #F * ℵ₀ := by
  refine mk_range_le.trans_eq ?_
  simp [mk_prod]

theorem aleph0_lt_reaping : ℵ₀ < reapingNumber := by
  obtain ⟨F,h,e⟩ := attains_reaping
  rw [← e]
  by_contra! u
  exact h.tails.uncountable.not_ge ((tails_bound F).trans
    ((mul_le_mul_left u _).trans_eq (aleph0_mul_eq le_rfl)))

theorem attains_monochrome : ∃ F, Monochrome F ∧ #F = reapingNumber := by
  obtain ⟨F,h,e⟩ := attains_reaping
  refine ⟨tails F,h.tails,le_antisymm ?_ h.tails.reaps.bound⟩
  exact (tails_bound F).trans_eq (by rw [e,mul_aleph0_eq aleph0_lt_reaping.le])

end PartitionCardinal
end
