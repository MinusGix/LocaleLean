/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.SpatialBands
import LocaleLean.SigmaSublocale.KernelPresentation
import LocaleLean.Integration.PointRecovery
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! # The logic of nonempty opens in a free filter

On a countable set take the empty set and the members of a free filter
as the opens. Every region is detected by the old points and one
generic point. This extra test is needed even when every subset of
the old points occurs as the trace of a complemented region.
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

@[instance_reducible] def topology (F : Filter α) : TopologicalSpace α where
  IsOpen S := S = ∅ ∨ S ∈ F
  isOpen_univ := Or.inr Filter.univ_mem
  isOpen_inter U V u v := by
    rcases u with rfl | a
    · exact Or.inl (Set.empty_inter _)
    rcases v with rfl | b
    · exact Or.inl (Set.inter_empty _)
    exact Or.inr (Filter.inter_mem a b)
  isOpen_sUnion S h := by
    by_cases e : ⋃₀ S = ∅
    · exact Or.inl e
    obtain ⟨x,U,m,k⟩ := Set.nonempty_iff_ne_empty.mpr e
    exact Or.inr (Filter.mem_of_superset
      ((h _ m).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨x,k⟩)) (Set.subset_sUnion_of_mem m))

def Presents (F : Filter α) : Prop :=
  ∀ S : Set α, IsOpen S ↔ S = ∅ ∨ S ∈ F

omit [TopologicalSpace α] in
theorem instance_topology (F : Filter α) : @Presents α (topology F) F := fun _ => Iff.rfl

variable (h : Presents F)

include h in
theorem mem {U : X} : (U : Set α).Nonempty ↔ (U : Set α) ∈ F :=
  ⟨fun k => ((h _).mp U.isOpen).resolve_left k.ne_empty, Filter.nonempty_of_mem⟩

include h in
theorem not_singleton [Infinite α] [T1Space α] (x : α) : ¬ IsOpen {x} := by
  intro o
  have a := ((h _).mp o).resolve_left (Set.singleton_nonempty x).ne_empty
  rcases (h _).mp (isClosed_singleton (x := x)).isOpen_compl with e | m
  · exact (Set.infinite_univ (α := α)) ((Set.finite_singleton x).subset
      (by
        intro y _
        by_contra n
        exact (show y ∈ (∅ : Set α) from e ▸ (show y ∈ ({x} : Set α)ᶜ from n)).elim))
  exact (Filter.nonempty_of_mem (Filter.inter_mem a m)).ne_empty (Set.inter_compl_self _)

/-- The point that accepts every nonempty open. -/
def generic (h : Presents F) : Point X where
  toFun U := (U : Set α).Nonempty
  map_bot' := propext ⟨by rintro ⟨_,k⟩; exact k,False.elim⟩
  map_top' := propext ⟨fun _ => trivial,fun _ => Filter.nonempty_of_mem
    (Filter.univ_mem (f := F))⟩
  map_inf' U V := propext ⟨fun ⟨x,u,v⟩ => ⟨⟨x,u⟩,⟨x,v⟩⟩,fun ⟨u,v⟩ =>
    Filter.nonempty_of_mem (Filter.inter_mem ((mem h).mp u) ((mem h).mp v))⟩
  map_σSup' w := by
    apply propext
    rw [Point.σSup_prop_iff]
    constructor
    · rintro ⟨x,t⟩
      obtain ⟨i,m⟩ := Opens.mem_iSup.mp t
      exact ⟨i,x,m⟩
    rintro ⟨i,x,m⟩
    exact ⟨x,le_σSup w i m⟩

def limit (h : Presents F) : L := kernel (generic h)

theorem limit_atom (h : Presents F) : IsAtom (limit h) := Point.kernel_atom _

theorem limit_open {U : X} : limit h ≤ openSub U ↔ (U : Set α).Nonempty :=
  Point.kernel_le_open_iff _ _

theorem limit_zero (h : Presents F) : limit h ≠ ⊥ := (limit_atom h).ne_bot

variable [Countable α] [T1Space α]

include h in
/-- Outside a nonempty open each point can be added separately,
then discarded by a complementary cut. -/
theorem below_nonempty {V : X} (v : (V : Set α).Nonempty) (l : footprint A ⊆ V) :
    A ≤ openSub V := by
  let : Nonempty α := ⟨v.choose⟩
  obtain ⟨e,s⟩ := exists_surjective_nat α
  let W (i : ℕ) : X := ⟨insert (e i) (V : Set α),(h _).mpr (Or.inr
    (Filter.mem_of_superset ((mem h).mp v) (Set.subset_insert _ _)))⟩
  have j : σSup W = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨i,rfl⟩ := s x
    exact le_σSup W i (Set.mem_insert _ _)
  suffices k : A ⊓ openSub (σSup W) ≤ openSub V by
    rwa [j,openSub_top,inf_top_eq] at k
  rw [inf_openSub_σSup]
  apply SigmaSublocale.iSup_le
  intro i
  by_cases t : e i ∈ V
  · exact inf_le_right.trans (openSub_mono (show W i ≤ V from
      Set.insert_subset t Set.Subset.rfl))
  have m : ¬atom (e i) ≤ A := fun k => t (l k)
  have a : A ≤ openSub (away (e i)) :=
    (atom_compl _).le_right_iff.mpr (((minimal _).not_le_iff_disjoint.mp m).symm)
  refine (inf_le_inf_right _ a).trans ?_
  rw [← openSub_inf]
  exact openSub_mono (fun x k => (show x = e i ∨ x ∈ V from k.2).resolve_left k.1)

/-- Containment in any open is determined by the ordinary tests
and the single generic test. -/
theorem below_open {V : X} :
    A ≤ openSub V ↔ footprint A ⊆ V ∧ (limit h ≤ A → limit h ≤ openSub V) := by
  refine ⟨fun k => ⟨fun _ a => mem_open.mp (le_trans a k),fun l => l.trans k⟩,?_⟩
  rintro ⟨l,g⟩
  by_cases v : (V : Set α).Nonempty
  · exact below_nonempty h v l
  have r : A ≤ limit h := by
    intro U W z
    change (U : Set α).Nonempty = (W : Set α).Nonempty at z
    by_cases n : (U : Set α).Nonempty
    · have s (Z : X) : footprint A ⊆ Z := fun x k => (v ⟨x,l k⟩).elim
      exact A.trans (A.symm ((le_open_iff_top_rel A U).mp (below_nonempty h n (s U))))
        ((le_open_iff_top_rel A W).mp (below_nonempty h (z.mp n) (s W)))
    have e : U = W := Opens.ext ((Set.not_nonempty_iff_eq_empty.mp n).trans
      (Set.not_nonempty_iff_eq_empty.mp (z ▸ n : ¬ (W : Set α).Nonempty)).symm)
    rw [e]
    exact A.refl _
  rcases (limit_atom h).le_iff.mp r with k | k
  · rw [k]
    exact bot_le
  exact r.trans (g k.ge)

theorem order :
    A ≤ B ↔ footprint A ⊆ footprint B ∧ (limit h ≤ A → limit h ≤ B) := by
  refine ⟨fun l => ⟨fun _ k => le_trans k l,fun k => k.trans l⟩,?_⟩
  rintro ⟨l,g⟩
  have step {U V : X} (k : B.rel U V) : A ⊓ openSub U ≤ A ⊓ openSub V := by
    have e := (rel_iff_restrictions B U V).mp k
    refine le_inf inf_le_left ((below_open h).mpr ⟨?_,?_⟩)
    · intro x r
      obtain ⟨a,m⟩ := le_inf_iff.mp (show atom x ≤ A ⊓ openSub U from r)
      exact mem_open.mp ((show atom x ≤ B ⊓ openSub U from le_inf (l a) m).trans
        (e.le.trans inf_le_right))
    intro r
    obtain ⟨a,m⟩ := le_inf_iff.mp r
    exact (le_inf (g a) m).trans (e.le.trans inf_le_right)
  intro U V k
  exact (rel_iff_restrictions A U V).mpr (le_antisymm (step k) (step (B.symm k)))

include h in
theorem atomic : IsAtomic L := by
  apply Point.atomic_iff.mpr
  intro A n
  by_cases k : limit h ≤ A
  · exact ⟨generic h,k⟩
  by_cases a : (footprint A).Nonempty
  · obtain ⟨x,l⟩ := a
    exact ⟨atSpace x,l⟩
  exact (n (bot_unique ((order h).mpr
    ⟨fun x b => (a ⟨x,b⟩).elim,fun t => (k t).elim⟩))).elim

include h in
theorem detects : Band.Detects X := Point.atomic_detects (atomic h)

include h in
theorem represents (Y : Type*) [SigmaFrame Y] : ProbabilityLaw.RepresentsMarked X Y :=
  (detects h).represents Y

end FilterOpens
end SpatialRegions
end
