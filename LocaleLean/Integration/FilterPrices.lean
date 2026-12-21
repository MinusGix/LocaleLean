/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.FilterMarks
import LocaleLean.Integration.ObservablePrices

/-! # Ordinary and Boolean prices on a filter logic

Ordinary outer price always includes the generic point on a
nonempty region. Boolean price includes it only when it belongs to
the region. These independent formulas explain the two different
reconstruction results.
-/

open scoped ENNReal
namespace SigmaValuation.FiniteLaw
open SigmaSublocale (openSub fittedHull)
variable {X : Type*} [SigmaFrame X]

/-- The outer price of a region is the Boolean price of its fitted hull.
This holds even if neither function is itself a valuation on regions. -/
theorem outer_hull (μ : FiniteLaw X) (A : SigmaSublocale X) :
    μ.val.outerSub A = μ.price (fittedHull A) := by
  let S := {W | ∃ u : X, A ≤ openSub u ∧ W = openSub u}
  have dir : DirectedOn (· ≥ ·) S := by
    rintro _ ⟨u,l,rfl⟩ _ ⟨v,m,rfl⟩
    exact ⟨_,⟨u ⊓ v,by rw [SigmaSublocale.openSub_inf]; exact le_inf l m,
      (SigmaSublocale.openSub_inf u v).symm⟩,inf_le_left,inf_le_right⟩
  have ne : S.Nonempty := ⟨_,⊤,by rw [SigmaSublocale.openSub_top]; exact le_top,rfl⟩
  refine le_antisymm (le_trans ?_ (μ.price_cocontinuous S dir ne).ge)
    (le_iInf₂ fun u l =>
      (μ.price_mono (sInf_le (show openSub u ∈ S from ⟨u,l,rfl⟩))).trans (μ.price_open u).le)
  apply le_iInf₂
  rintro _ ⟨u,l,rfl⟩
  exact (μ.val.outerSub_le_of_le l).trans (μ.price_open u).ge

end SigmaValuation.FiniteLaw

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
variable (h : Presents F) [Infinite α] [T1Space α] [Countable α]

omit [Infinite α] [Countable α] in
theorem footprint_hull (A : L) : footprint (fittedHull A) = footprint A := by
  refine Set.Subset.antisymm ?_ (fun _ l => le_trans l (le_fittedHull A))
  intro x k
  by_contra n
  have l := (atom_compl x).le_right_iff.mpr
    (((minimal x).not_le_iff_disjoint.mp n).symm)
  exact mem_open.mp ((le_fittedHull_iff _ _).mp k _ l) rfl

omit [Infinite α] [Countable α] [T1Space α] in
theorem limit_hull : limit h ≤ fittedHull A ↔ A ≠ ⊥ := by
  rw [le_fittedHull_iff]
  refine ⟨fun k e => ?_,fun n U l => (limit_open h).mpr ?_⟩
  · have t := k ⊥ (e.le.trans bot_le)
    rw [openSub_bot] at t
    exact limit_zero h (bot_unique t)
  by_contra m
  have t : U = ⊥ := Opens.ext (Set.not_nonempty_iff_eq_empty.mp m)
  rw [t,openSub_bot] at l
  exact n (bot_unique l)

omit [Infinite α] [Countable α] in
theorem strict_iff (μ : FiniteLaw X) :
    Random.IsFaithful μ.val ↔ ∀ x : α, μ.price (atom x) ≠ 0 := by
  refine ⟨fun f x z => ?_,fun k => μ.carrier_top.mp (cover fun x => ?_)⟩
  · have r := zero_rare z
    rw [μ.carrier_top.mpr f] at r
    exact (minimal x).ne_bot ((basis_regions X).rare_iff.mp r _ le_rfl ⟨_,atom_compl x⟩)
  by_contra n
  apply k x
  apply price_zero_iff.mpr
  intro ν l r
  exact eq_zero_of_carrier (((minimal x).le_iff.mp r).resolve_right
    (fun e => n (e.ge.trans (carrier_mono l))))

include h in
theorem rare_iff : IsRare A ↔ A ≤ limit h := by
  refine ⟨fun r => (order h).mpr ⟨?_,fun _ => le_rfl⟩,fun l Y t => ?_⟩
  · intro x k
    exact ((minimal x).ne_bot ((basis_regions X).rare_iff.mp r _ k ⟨_,atom_compl x⟩)).elim
  exact limit_rare h Y (t.trans (sup_le_sup_right l _))

theorem extends_iff (μ : FiniteLaw X) :
    (∃ ρ : SigmaValuation L, ρ.onOpens = μ.val) ↔ μ.price (limit h) = 0 := by
  have c := complemented_ccc (faithful (α := α)).choose_spec
  rw [extension_iff_boolean c,boolean_iff_rare c]
  exact ⟨fun k => k _ (limit_rare h),fun k _ r =>
    bot_unique ((μ.price_mono ((rare_iff h).mp r)).trans_eq k)⟩

/-- For a fixed footprint, add the generic point iff the flag is true. -/
def code (S : Set α) (b : Prop) : Set (Option α) :=
  {i | match i with
    | some x => x ∈ S
    | none => b}

theorem region_event (A : L) :
    events h (Band.ofRegion A) = code (footprint A) (limit h ≤ A) := by
  ext i
  cases i <;> rw [events_mem] <;> rfl

theorem hull_event (A : L) :
    events h (Band.ofRegion (fittedHull A)) = code (footprint A) (A ≠ ⊥) := by
  rw [region_event,footprint_hull,propext (limit_hull h)]

theorem price (μ : FiniteLaw X) (A : L) :
    μ.price A = μ.bandLaw ((events h).symm (code (footprint A) (limit h ≤ A))) := by
  rw [← region_event h,(events h).symm_apply_apply,Band.region_price]

theorem ordinary (μ : FiniteLaw X) (A : L) :
    μ.val.outerSub A = μ.bandLaw ((events h).symm (code (footprint A) (A ≠ ⊥))) := by
  rw [μ.outer_hull,← hull_event h,(events h).symm_apply_apply,Band.region_price]

omit [Infinite α] [Countable α] [T1Space α] in
theorem complemented_empty (c : C) : c.elt = ⊥ ↔ points c = ∅ := by
  constructor
  · intro z
    exact Set.eq_empty_of_forall_notMem fun x k => (minimal x).ne_bot (bot_unique (le_trans k z.le))
  exact fun n => bot_unique (points_le.mpr (by rw [n]; simp))

theorem ordinary_complemented (μ : FiniteLaw X) (c : C) :
    μ.val.outerSub c.elt = μ.bandLaw ((events h).symm (code (points c) (points c ≠ ∅))) := by
  rw [ordinary h,ne_eq,propext (complemented_empty c)]
  rfl

end FilterOpens
end SpatialRegions
end
