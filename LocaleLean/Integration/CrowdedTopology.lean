/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import Mathlib.Topology.Instances.Rat
import Mathlib.Order.Zorn

/-! # A countable crowded Hausdorff space in which every set is locally closed

Maximize an intersection basis without singletons. A dense set can be
adjoined to it, since deleting one point from an open leaves an open.
Consequently every dense set is open, the submaximality property.
-/

namespace CrowdedTopology
variable {α : Type*}

private def Admissible (B : Set (Set α)) : Prop :=
  (∀ U ∈ B, ∀ V ∈ B, U ∩ V ∈ B) ∧ ∀ x : α, {x} ∉ B

private theorem adjoin {B : Set (Set α)} (u : Set.univ ∈ B)
    (m : Maximal Admissible B) {A : Set α}
    (h : ∀ U ∈ B, ∀ x : α, U ∩ A ≠ {x}) : A ∈ B := by
  let C := {U | U ∈ B ∨ ∃ V ∈ B, U = V ∩ A}
  have c : Admissible C := by
    refine ⟨?_,?_⟩
    · intro U a V b
      rcases a with a | ⟨W,w,rfl⟩ <;> rcases b with b | ⟨Z,z,rfl⟩
      · exact Or.inl (m.1.1 U a V b)
      · exact Or.inr ⟨_,m.1.1 U a Z z,(Set.inter_assoc _ _ _).symm⟩
      · exact Or.inr ⟨_,m.1.1 W w V b,by ext; simp [and_comm,and_left_comm]⟩
      · exact Or.inr ⟨_,m.1.1 W w Z z,by ext; simp [and_assoc,and_comm,and_left_comm]⟩
    rintro x (k | ⟨U,v,e⟩)
    · exact m.1.2 x k
    exact h U v x e.symm
  exact m.2 c (fun _ l => Or.inl l) (Or.inr ⟨_,u,(Set.univ_inter _).symm⟩)

/-- The ordinary topology of the rationals supplies the initial Hausdorff basis. -/
theorem refine_topology [t : TopologicalSpace α] [T1Space α]
    (k : ∀ x : α, ¬ IsOpen {x}) :
    ∃ g : TopologicalSpace α, g ≤ t ∧ (∀ x : α, ¬ @IsOpen α g {x}) ∧
      ∀ A : Set α, @IsLocallyClosed α g A := by
  obtain ⟨B,b,m⟩ : ∃ B, {U : Set α | IsOpen U} ⊆ B ∧ Maximal Admissible B := by
    refine zorn_subset_nonempty {B | Admissible B} ?_ _ ⟨fun _ a _ b => IsOpen.inter a b,k⟩
    intro c s h _
    refine ⟨⋃₀ c,⟨?_,?_⟩,fun _ => Set.subset_sUnion_of_mem⟩
    · rintro U ⟨u,a,p⟩ V ⟨v,d,q⟩
      obtain ⟨e,o,f,g⟩ := h.directedOn _ a _ d
      exact ⟨_,o,(s o).1 _ (f p) _ (g q)⟩
    rintro x ⟨u,a,p⟩
    exact (s a).2 x p
  have un : Set.univ ∈ B := b isOpen_univ
  have unions (S : Set (Set α)) (p : ∀ V ∈ S, V ∈ B) : ⋃₀ S ∈ B := by
    apply adjoin un m
    intro U a x e
    obtain ⟨z,V,v,w⟩ := show x ∈ U ∩ ⋃₀ S by rw [e]; exact Set.mem_singleton _
    apply m.1.2 x
    have t : U ∩ V = {x} := Set.Subset.antisymm
      ((Set.inter_subset_inter_right _ (Set.subset_sUnion_of_mem v)).trans e.le)
      (Set.singleton_subset_iff.mpr ⟨z,w⟩)
    exact t ▸ m.1.1 _ a _ (p V v)
  have co (x : α) : ({x} : Set α)ᶜ ∈ B := b isClosed_singleton.isOpen_compl
  let g : TopologicalSpace α := ⟨(· ∈ B),un,fun _ _ a d => m.1.1 _ a _ d,unions⟩
  refine ⟨g,fun _ h => b h,m.1.2,?_⟩
  intro A
  let V := ⋃₀ {U | U ∈ B ∧ Disjoint U A}
  have o : @IsOpen α g V := unions _ (fun _ h => h.1)
  have d : Disjoint V A := by
    apply Set.disjoint_left.mpr
    rintro x ⟨U,⟨_,v⟩,u⟩
    exact Set.disjoint_left.mp v u
  have a : A ∪ V ∈ B := by
    apply adjoin un m
    intro U p x e
    have r : U \ {x} ∈ B := m.1.1 _ p _ (co x)
    have w : Disjoint (U \ {x}) A := Set.disjoint_left.mpr fun _ y z =>
      y.2 (e.le ⟨y.1,Or.inl z⟩)
    have s : U \ {x} ⊆ V := Set.subset_sUnion_of_mem ⟨r,w⟩
    apply m.1.2 x
    have l : U = {x} := by
      refine Set.Subset.antisymm (fun y u => ?_) (e.ge.trans Set.inter_subset_left)
      by_contra n
      exact n (e.le ⟨u,Or.inr (s ⟨u,n⟩)⟩)
    exact l ▸ p
  refine ⟨A ∪ V,Vᶜ,a,⟨by simpa only [compl_compl] using o⟩,?_⟩
  exact Set.Subset.antisymm (fun _ h => ⟨Or.inl h,Set.disjoint_left.mp d.symm h⟩)
    (fun _ h => h.1.resolve_right h.2)

theorem example_rat :
    ∃ g : TopologicalSpace ℚ, @T2Space ℚ g ∧ (∀ x : ℚ, ¬ @IsOpen ℚ g {x}) ∧
      ∀ A : Set ℚ, @IsLocallyClosed ℚ g A := by
  have sep := @t2_separation ℚ _ _
  obtain ⟨g,l,k,c⟩ := refine_topology (α := ℚ) (fun x => not_isOpen_singleton x)
  refine ⟨g,⟨?_⟩,k,c⟩
  intro x y e
  obtain ⟨U,V,a,b,h,j,d⟩ := sep e
  exact ⟨U,V,l _ a,l _ b,h,j,d⟩

end CrowdedTopology
