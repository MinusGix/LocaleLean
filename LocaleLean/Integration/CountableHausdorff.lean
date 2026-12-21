/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.SpatialRegions
import LocaleLean.Integration.NullPieces

/-! # Countable Hausdorff spaces have only point-supported finite laws

Each singleton is the meet of its open neighbourhoods in sublocale
order. The ordinary and Boolean prices of a singleton therefore agree.
Countable subadditivity now excludes finite laws missing all points.
-/

open TopologicalSpace SigmaSublocale SigmaValuation SigmaCompleteLattice
open LocaleLean.Integration Order
open scoped ENNReal
noncomputable section
namespace SpatialRegions
variable {α : Type*} [TopologicalSpace α]
local notation "X" => Opens α
local notation "L" => SigmaSublocale (Opens α)
local notation "C" => Clopen (SigmaSublocale (Opens α))
open FiniteLaw

/-- Positive weights on a surjective list separate comparable opens. -/
def law (e : ℕ → α) : ProbabilityLaw X :=
  ⟨geometric (fun i => dirac (atSpace (e i))),inferInstance⟩

theorem strict {e : ℕ → α} (onto : Function.Surjective e) :
    Random.IsFaithful (law e).val := by
  intro U V l p
  refine le_antisymm l ?_
  intro x a
  by_contra n
  obtain ⟨i,rfl⟩ := onto x
  apply (geometric_strict _ l i ?_).ne p
  rw [dirac_apply,dirac_apply,ite_eq_right (show ¬ atSpace (e i) U from n),
    ite_eq_left (show atSpace (e i) V from a)]
  exact zero_lt_one

theorem faithful [Countable α] [Nonempty α] : ∃ μ : FiniteLaw X, Random.IsFaithful μ.val := by
  obtain ⟨e,z⟩ := exists_surjective_nat α
  exact ⟨(law e).finite,strict z⟩

variable [Countable α] [T2Space α]

def neighbourhoods (x : α) : Set L := openSub '' {U : X | x ∈ U}

/-- For each point the complement is a countable union of opens
each disjoint from a neighbourhood of the point. -/
theorem singleton_meet (x : α) : InfSet.sInf (neighbourhoods x) = atom x := by
  have step (y : α) : ∃ U V : X, x ∈ U ∧ (y ≠ x → y ∈ V) ∧ Disjoint U V := by
    by_cases n : x = y
    · exact ⟨⊤,⊥,Opens.mem_top _,fun h => (h n.symm).elim,disjoint_bot_right⟩
    obtain ⟨U,V,u,v,a,b,d⟩ := t2_separation n
    exact ⟨⟨U,u⟩,⟨V,v⟩,a,fun _ => b,fun _ l r z k => Set.disjoint_left.mp d (l k) (r k)⟩
  choose U V a b d using step
  have : Nonempty α := ⟨x⟩
  obtain ⟨e,k⟩ := exists_surjective_nat α
  have t : away x ≤ σSup (V ∘ e) := by
    intro y n
    obtain ⟨i,rfl⟩ := k y
    exact le_σSup (V ∘ e) i (b (e i) n)
  refine le_antisymm ((atom_compl x).le_left_iff.mpr
    (Disjoint.mono_right (openSub_mono t) ?_)) ?_
  · rw [disjoint_iff,inf_openSub_σSup]
    apply bot_unique
    refine SigmaSublocale.iSup_le _ _ fun i => ?_
    have l : InfSet.sInf (neighbourhoods x) ≤ openSub (U (e i)) :=
      _root_.sInf_le (Set.mem_image_of_mem _ (a _))
    refine (inf_le_inf_right _ l).trans ?_
    rw [Function.comp_apply,← openSub_inf,(d _).eq_bot,openSub_bot]
  apply _root_.le_sInf
  rintro _ ⟨U,h,rfl⟩
  exact mem_open.mpr h

theorem singleton_price (μ : FiniteLaw X) (x : α) :
    μ.val.outerSub (atom x) = μ.price (atom x) := by
  refine le_antisymm ?_ (μ.price_le_outer _)
  have d : DirectedOn (· ≥ ·) (neighbourhoods x) := by
    rintro _ ⟨U,h,rfl⟩ _ ⟨V,k,rfl⟩
    exact ⟨_,⟨U ⊓ V,⟨h,k⟩,rfl⟩,openSub_mono inf_le_left,openSub_mono inf_le_right⟩
  have n : (neighbourhoods x).Nonempty := ⟨_,⊤,Opens.mem_top x,rfl⟩
  have t := μ.price_cocontinuous _ d n
  rw [singleton_meet] at t
  rw [t]
  refine le_iInf fun A => le_iInf fun h => ?_
  obtain ⟨U,a,rfl⟩ := h
  rw [price_open]
  exact μ.val.outerSub_le_of_le (mem_open.mpr a)

/-- A nonzero finite law has nonzero Boolean price on at least one singleton. -/
theorem zero_of_points {μ : FiniteLaw X} (h : ∀ x, μ.price (atom x) = 0) : μ = 0 := by
  apply eq_zero_of_top
  cases isEmpty_or_nonempty α with
  | inl emp =>
    have k : (⊤ : X) = ⊥ := Opens.ext (Set.ext fun x => (emp.false x).elim)
    rw [k,SigmaValuation.map_bot]
  | inr ne =>
    obtain ⟨e,t⟩ := exists_surjective_nat α
    have k : SigmaSublocale.iSup (atom ∘ e) = ⊤ := by
      apply cover
      intro x
      obtain ⟨i,rfl⟩ := t x
      exact SigmaSublocale.le_iSup _ i
    rw [← outerSub_top,← k]
    exact outerSub_iSup_null fun i => (singleton_price μ (e i)).trans (h _)

/-- All finite laws admit cocontinuous extensions, irrespective of base size. -/
theorem universal : UniversalExtension X := by
  intro μ
  apply μ.boolean_of_rare
  intro A h
  apply price_zero_iff.mpr
  intro ν _ l
  apply zero_of_points
  intro x
  apply price_zero_iff.mpr
  intro ρ m k
  have z : ρ.carrier = ⊥ := by
    rcases (minimal x).le_iff.mp k with e | e
    · exact e
    exact ((minimal x).ne_bot ((basis_regions X).rare_iff.mp h _
      (e.ge.trans ((carrier_mono m).trans l)) ⟨_,atom_compl x⟩)).elim
  exact eq_zero_of_top (ρ.carrier_price.symm.trans (by rw [z,price_bot]))

end SpatialRegions
end
