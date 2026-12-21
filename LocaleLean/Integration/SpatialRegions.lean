/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.AtomicProbability
import LocaleLean.Integration.MissingMarks

/-! # The point trace of complemented regions

On any space this trace reflects order. In a space in which every
subset is locally closed it is onto. The corresponding statements for
arbitrary sublocales can fail even on a countable Hausdorff space.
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

def atSpace (x : α) : Point X where
  toFun A := x ∈ A
  map_bot' := rfl
  map_top' := propext ⟨fun _ => trivial,fun _ => Opens.mem_top _⟩
  map_inf' _ _ := rfl
  map_σSup' _ := propext (Opens.mem_iSup.trans (Point.σSup_prop_iff _).symm)

def atom (x : α) : L := kernel (atSpace x)

theorem minimal (x : α) : IsAtom (atom x) := Point.kernel_atom _

theorem mem_open {x : α} {U : X} : atom x ≤ openSub U ↔ x ∈ U :=
  Point.kernel_le_open_iff _ _

theorem cover {A : L} (h : ∀ x, atom x ≤ A) : A = ⊤ := by
  apply top_unique
  intro U V e
  change U = V
  exact Opens.ext (Set.ext fun x => (show (x ∈ U) = (x ∈ V) from h x U V e).to_iff)

theorem side {x : α} {A B : L} (k : IsCompl A B) : atom x ≤ B ↔ ¬atom x ≤ A := by
  refine ⟨fun b a => (minimal x).ne_bot (bot_unique (k.disjoint a b)),fun n => ?_⟩
  exact ((atom_or (minimal x)).mp (k.sup_eq_top.ge.trans' le_top)).resolve_left n

def points (c : C) : Set α := {x | atom x ≤ c.elt}

theorem points_compl (c : C) : points cᶜ = (points c)ᶜ := Set.ext fun _ => side c.isCompl'

theorem points_le {c : C} {A : L} : c.elt ≤ A ↔ ∀ x ∈ points c, atom x ≤ A := by
  refine ⟨fun _ x k => le_trans k ‹c.elt ≤ A›,fun k => ?_⟩
  have t : A ⊔ c.compl = ⊤ := by
    apply cover
    intro x
    by_cases h : x ∈ points c
    · exact (k x h).trans le_sup_left
    exact ((side c.isCompl').mpr h).trans le_sup_right
  calc
    c.elt = c.elt ⊓ (A ⊔ c.compl) := by rw [t,inf_top_eq]
    _ ≤ A := by rw [inf_sup_left,c.isCompl'.inf_eq_bot,sup_bot_eq]; exact inf_le_right

theorem compare {c d : C} : points c ⊆ points d ↔ c ≤ d := points_le.symm

theorem realized {S : Set α} (h : IsLocallyClosed S) : ∃ c : C, points c = S := by
  obtain ⟨U,V,a,b,rfl⟩ := h
  refine ⟨Clopen.ofOpenSub ⟨U,a⟩ ⊓ Clopen.ofClosedSub ⟨Vᶜ,b.isOpen_compl⟩,?_⟩
  ext x
  change atom x ≤ openSub (⟨U,a⟩ : X) ⊓ closedSub (⟨Vᶜ,b.isOpen_compl⟩ : X) ↔ _
  rw [le_inf_iff,side (openSub_isCompl_closedSub _),mem_open,mem_open]
  exact and_congr Iff.rfl not_not

def pointsIso (h : ∀ S : Set α, IsLocallyClosed S) : C ≃o Set α :=
  OrderIso.ofSurjective (f := {
    toFun := points
    inj' := fun _ _ e => le_antisymm (compare.mp e.le) (compare.mp e.ge)
    map_rel_iff' := compare }) (fun S => realized (h S))

section Singletons
variable [T1Space α]

def away (x : α) : X := ⟨{x}ᶜ,isClosed_singleton.isOpen_compl⟩

theorem atom_closed (x : α) : closedSub (away x) = atom x := by
  apply le_antisymm
  · intro U V e
    change (x ∈ U) = (x ∈ V) at e
    change U ⊔ away x = V ⊔ away x
    apply Opens.ext
    ext y
    change y ∈ U ⊔ away x ↔ y ∈ V ⊔ away x
    by_cases d : y = x
    · subst y
      rw [Opens.mem_sup,Opens.mem_sup,e]
    have j : y ∈ away x := d
    simp only [Opens.mem_sup,j,or_true]
  exact (side (openSub_isCompl_closedSub _)).mpr (by rw [mem_open]; exact fun n => n rfl)

theorem atom_compl (x : α) : IsCompl (atom x) (openSub (away x)) := by
  rw [← atom_closed]
  exact closedSub_isCompl_openSub _

theorem dense_away (x : α) (h : ¬IsOpen {x}) : densestSub ≤ openSub (away x) := by
  rw [le_open_iff_top_rel,densestSub_rel]
  intro U
  rw [top_inf_eq]
  refine ⟨by rintro rfl; simp,fun z => ?_⟩
  apply bot_unique
  intro y a
  exfalso
  have s : (U : Set α) ⊆ {x} := by
    intro w b
    by_contra d
    have g : w ∈ away x ⊓ U := ⟨d,b⟩
    rw [z] at g
    exact g
  have e : y = x := s a
  subst y
  exact h ((Set.Subset.antisymm s (Set.singleton_subset_iff.mpr a)) ▸ U.isOpen)

omit [T1Space α] in
theorem dense_nonempty [Nonempty α] : (densestSub : L) ≠ ⊥ := by
  intro e
  have t : (⊤ : X) = ⊥ := densestSub_isDense.eq_bot (by rw [e]; trivial)
  obtain ⟨x⟩ := ‹Nonempty α›
  have a : x ∈ (⊤ : X) := Opens.mem_top x
  rw [t] at a
  exact a

theorem dense_uncomplemented [Nonempty α] (h : ∀ x : α, ¬ IsOpen {x}) :
    ¬ IsComplemented (densestSub : L) := by
  rintro ⟨V,v⟩
  let c : C := ⟨_,_,v⟩
  apply dense_nonempty (α := α)
  apply bot_unique
  change c.elt ≤ ⊥
  apply points_le.mpr
  intro x t
  exact ((side (atom_compl x)).mp ((show atom x ≤ densestSub from t).trans
    (dense_away x (h x))) le_rfl).elim

end Singletons
end SpatialRegions
end
