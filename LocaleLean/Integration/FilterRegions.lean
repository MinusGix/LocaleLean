/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.FilterOpens
import LocaleLean.Integration.AtomicBands

/-! # The one-point description of filter logics

The regions are exactly the closed sets of the ordinary one-point
filter extension. Every set containing the extra point occurs. Without
it the ordinary part must be small for the filter.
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
namespace FilterOpens
open FiniteLaw
variable {F : Filter α} [F.NeBot] {A B : SigmaSublocale (Opens α)}
variable (h : Presents F)

include h in
theorem large_forces (k : (footprint A)ᶜ ∉ F) : limit h ≤ A := by
  have r {U V : X} (e : A.rel U V) (u : (U : Set α).Nonempty) : (V : Set α).Nonempty := by
    by_contra n
    apply k
    apply Filter.mem_of_superset ((mem h).mp u)
    intro x m a
    have t := show (x ∈ U) = (x ∈ V) from (show atom x ≤ A from a) _ _ e
    exact n ⟨x,t.mp m⟩
  intro U V e
  exact propext ⟨r e,r (A.symm e)⟩

theorem limit_onSet (S : Set α) : limit h ≤ onSet S ↔ Sᶜ ∉ F := by
  refine ⟨fun l k => ?_,fun n => ?_⟩
  · let V : X := ⟨Sᶜ,(h _).mpr (Or.inr k)⟩
    have r : onSet S ≤ closedSub V := onSet_le.mpr fun x a =>
      (side (openSub_isCompl_closedSub V)).mpr fun b => (mem_open.mp b) a
    have g : limit h ≤ openSub V := (limit_open h).mpr (Filter.nonempty_of_mem k)
    exact limit_zero h (bot_unique ((openSub_isCompl_closedSub V).disjoint g (l.trans r)))
  apply large_forces h
  intro m
  exact n (Filter.mem_of_superset m (Set.compl_subset_compl.mpr (onSet_le.mp le_rfl)))

variable [Infinite α] [T1Space α]

theorem limit_misses (x : α) : ¬ atom x ≤ limit h := by
  have m : limit h ≤ openSub (away x) := by
    obtain ⟨y,k⟩ := exists_ne x
    exact (limit_open h).mpr ⟨y,k⟩
  exact fun l => mem_open.mp (l.trans m) rfl

theorem no_points : footprint (limit h) = ∅ :=
  Set.eq_empty_of_forall_notMem (limit_misses h)

theorem limit_uncomplemented : ¬ IsComplemented (limit h) := by
  rintro ⟨B,k⟩
  let c : C := ⟨_,_,k⟩
  apply limit_zero h
  exact bot_unique ((points_le (c := c)).mpr fun x m => (limit_misses h x m).elim)

theorem limit_rare : IsRare (limit h) := by
  apply (basis_regions X).rare_iff.mpr
  intro B l k
  exact ((limit_atom h).le_iff.mp l).resolve_right (fun e => limit_uncomplemented h (e ▸ k))

omit [Infinite α] in
theorem dot_inj : Function.Injective (atom (α := α)) := by
  intro x y e
  by_contra d
  have a := (mem_open (x := x) (U := away y)).mpr d
  rw [e] at a
  exact mem_open.mp a rfl

def option : Option α → Point X
  | none => generic h
  | some x => atSpace x

theorem option_injective : Function.Injective (option h) := by
  intro i j e
  have k := congrArg (fun p : Point X => kernel p) e
  cases i <;> cases j
  · rfl
  · exact (limit_misses h _ k.ge).elim
  · exact (limit_misses h _ k.le).elim
  exact congrArg some (dot_inj k)

variable [Countable α]

omit [Infinite α] in
theorem option_surjective : Function.Surjective (option h) := by
  intro p
  rcases Classical.em (limit h ≤ kernel p) with k|k
  · exact ⟨none,Point.atomEquiv.injective
      (Subtype.ext ((p.kernel_atom.le_iff.mp k).resolve_left (limit_zero h)))⟩
  by_cases s : (footprint (kernel p)).Nonempty
  · obtain ⟨x,m⟩ := s
    exact ⟨some x,Point.atomEquiv.injective (Subtype.ext
      ((p.kernel_atom.le_iff.mp m).resolve_left (minimal x).ne_bot))⟩
  exact (p.kernel_ne_bot (bot_unique ((order h).mpr
    ⟨fun x b => (s ⟨x,b⟩).elim,fun l => (k l).elim⟩))).elim

def pointEquiv (h : Presents F) : Option α ≃ Point X :=
  Equiv.ofBijective (option h) ⟨option_injective h,option_surjective h⟩

def events (h : Presents F) : Band X ≃o Set (Option α) := by
  let : Countable (Point X) := Countable.of_equiv _ (pointEquiv h)
  exact (Band.powerset (Band.atomic_countable (atomic h))).trans
    (pointEquiv h).symm.toOrderIsoSet

abbrev model (F : Filter α) := {p : Set α × Prop // ¬ p.2 → p.1ᶜ ∈ F}

/-- The second coordinate records whether the extra atom is present. -/
def regions (h : Presents F) : L ≃o model F :=
  OrderIso.ofSurjective (f := {
    toFun A := ⟨(footprint A,limit h ≤ A),fun n => by_contra fun k => n (large_forces h k)⟩
    inj' := fun _ _ e => le_antisymm ((order h).mpr
      (show _ ≤ _ from (congrArg Subtype.val e).le))
      ((order h).mpr (show _ ≤ _ from (congrArg Subtype.val e).ge))
    map_rel_iff' := (order h).symm }) (by
      rintro ⟨⟨S,b⟩,m⟩
      by_cases k : b
      · refine ⟨onSet S ⊔ limit h,Subtype.ext (Prod.ext ?_ (propext ?_))⟩
        · change footprint (onSet S ⊔ limit h) = S
          rw [show footprint (onSet S ⊔ limit h) = footprint (onSet S) ∪ footprint (limit h)
            from Set.ext fun x => atom_or (minimal x),footprint_set,no_points,Set.union_empty]
        exact ⟨fun _ => k,fun _ => le_sup_right⟩
      exact ⟨onSet S,Subtype.ext (Prod.ext (footprint_set _)
        (propext ⟨fun l => ((limit_onSet h S).mp l (m k)).elim,fun l => (k l).elim⟩))⟩)

end FilterOpens
end SpatialRegions
end
