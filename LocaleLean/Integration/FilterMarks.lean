/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.FilterRegions
import LocaleLean.Integration.CrowdedLogic

/-! # A filter logic read from the order of its regions

The unique uncomplemented atom is the generic point. It selects
the nonempty observable opens among the complemented regions. The
filter itself is recovered on the set of complemented atoms.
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
variable (h : Presents F) [Infinite α] [T1Space α] [Countable α]

theorem dot_limit : (IsAtom A ∧ ¬ IsComplemented A) ↔ A = limit h := by
  refine ⟨fun ⟨a,n⟩ => ?_,by rintro rfl; exact ⟨limit_atom h,limit_uncomplemented h⟩⟩
  obtain ⟨i,e⟩ := option_surjective h (Point.ofAtom a)
  have k : kernel (option h i) = A :=
    (congrArg (fun p : Point X => kernel p) e).trans (Point.kernel_ofAtom a)
  cases i with
  | none => exact k.symm
  | some x =>
    change atom x = A at k
    exact (n (k ▸ (show IsComplemented (atom x) from ⟨_,atom_compl _⟩))).elim

theorem limit_dense : limit h = densestSub := by
  have k : (densestSub : L) ≤ limit h := by
    apply (order h).mpr
    rw [empty_footprint (not_singleton h)]
    exact ⟨Set.empty_subset _,fun _ => le_rfl⟩
  exact ((limit_atom h).le_iff.mp k).resolve_left dense_nonempty |>.symm

omit [Countable α] [T1Space α] [Infinite α] in
theorem complement_large (a : IsComplemented A) (l : limit h ≤ A) : footprint A ∈ F := by
  obtain ⟨B,k⟩ := a
  have t : (footprint B)ᶜ ∈ F :=
    by_contra fun n => limit_zero h (bot_unique (k.disjoint l (large_forces h n)))
  have e : footprint B = (footprint A)ᶜ := Set.ext fun _ => side k
  rwa [e,compl_compl] at t

omit [Infinite α] in
theorem is_open_iff :
    (∃ U : X, openSub U = A) ↔ A = ⊥ ∨ IsComplemented A ∧ limit h ≤ A := by
  constructor
  · rintro ⟨U,rfl⟩
    by_cases k : (U : Set α).Nonempty
    · exact Or.inr ⟨⟨_,openSub_isCompl_closedSub _⟩,(limit_open h).mpr k⟩
    exact Or.inl (by rw [show U = ⊥ from Opens.ext
      (Set.not_nonempty_iff_eq_empty.mp k),openSub_bot])
  rintro (rfl | ⟨c,l⟩)
  · exact ⟨⊥,openSub_bot⟩
  let U : X := ⟨footprint A,(h _).mpr (Or.inr (complement_large h c l))⟩
  have n : (U : Set α).Nonempty := Filter.nonempty_of_mem (complement_large h c l)
  have e : footprint (openSub U) = footprint A := Set.ext fun _ => mem_open
  exact ⟨U,le_antisymm ((order h).mpr ⟨e.le,fun _ => l⟩) (below_nonempty h n le_rfl)⟩

include h in
theorem intrinsic :
    (∃ U : X, openSub U = A) ↔ A = ⊥ ∨
      IsComplemented A ∧ ∀ D, IsAtom D → ¬ IsComplemented D → D ≤ A := by
  rw [is_open_iff h]
  exact or_congr Iff.rfl (and_congr Iff.rfl
    ⟨fun l D k n => ((dot_limit h).mp ⟨k,n⟩).le.trans l,
      fun t => t _ (limit_atom h) (limit_uncomplemented h)⟩)

omit [Countable α] [T1Space α] [Infinite α] in
theorem clopen_large (S : Set α) :
    (∃ c : C, limit h ≤ c.elt ∧ points c = S) ↔ S ∈ F := by
  refine ⟨?_,fun k => ?_⟩
  · rintro ⟨c,l,rfl⟩
    exact complement_large h ⟨_,c.isCompl'⟩ l
  let U : X := ⟨S,(h _).mpr (Or.inr k)⟩
  exact ⟨Clopen.ofOpenSub U,(limit_open h).mpr (Filter.nonempty_of_mem k),
    Set.ext fun _ => mem_open⟩

omit [Countable α] [T1Space α] [Infinite α] in
theorem clopen_small (S : Set α) :
    (∃ c : C, ¬ limit h ≤ c.elt ∧ points c = S) ↔ Sᶜ ∈ F := by
  refine ⟨?_,fun k => ?_⟩
  · rintro ⟨c,l,rfl⟩
    exact by_contra fun n => l (large_forces h n)
  obtain ⟨c,l,m⟩ := (clopen_large h Sᶜ).mpr k
  exact ⟨cᶜ,fun n => limit_zero h (bot_unique (c.isCompl'.disjoint l n)),
    by rw [points_compl,m,compl_compl]⟩

theorem events_mem (i : Option α) (A : L) :
    i ∈ events h (Band.ofRegion A) ↔ kernel (option h i) ≤ A := by
  change i ∈ (pointEquiv h).symm '' Band.pointSet (Band.ofRegion A) ↔ _
  rw [Band.pointSet_region,Set.mem_image_equiv]
  rfl

theorem event_mark (U : Band X) :
    U ∈ Band.marks X ↔
      (none ∈ events h U ∧ some ⁻¹' events h U ∈ F) ∨
      (none ∉ events h U ∧ (some ⁻¹' events h U)ᶜ ∈ F) := by
  have e (c : C) : some ⁻¹' events h (Band.mark X c) = points c :=
    Set.ext fun x => events_mem h (some x) _
  have l (c : C) : none ∈ events h (Band.mark X c) ↔ limit h ≤ c.elt :=
    events_mem h none _
  constructor
  · rintro ⟨c,rfl⟩
    rw [e,l]
    by_cases t : limit h ≤ c.elt
    · exact Or.inl ⟨t,(clopen_large h _).mp ⟨_,t,rfl⟩⟩
    exact Or.inr ⟨t,(clopen_small h _).mp ⟨_,t,rfl⟩⟩
  intro t
  have r : ∃ c : C, (limit h ≤ c.elt ↔ none ∈ events h U) ∧
      points c = some ⁻¹' events h U := by
    rcases t with ⟨a,b⟩ | ⟨a,b⟩
    · obtain ⟨c,k,m⟩ := (clopen_large h _).mpr b
      exact ⟨_,iff_of_true k a,m⟩
    obtain ⟨c,k,m⟩ := (clopen_small h _).mpr b
    exact ⟨_,iff_of_false k a,m⟩
  obtain ⟨c,k,m⟩ := r
  refine ⟨c,(events h).injective (Set.ext ?_)⟩
  rintro (_|x)
  · exact (l c).trans k
  exact Set.ext_iff.mp ((e c).trans m) x

include h in
theorem not_universal : ¬ UniversalExtension X := by
  intro u
  obtain ⟨μ,k⟩ := faithful (α := α)
  have d := (boolean_iff_rare (complemented_ccc k) (pointLaw (generic h))).mp
    (u _) _ (limit_rare h)
  have z : (pointLaw (generic h)).carrier ≤ limit h := (point_carrier _).le
  exact one_ne_zero ((IsProbabilityValuation.measure_top (μ := dirac (generic h))).symm.trans
    ((full_iff.mpr z).symm.trans d))

end FilterOpens
end SpatialRegions
end
