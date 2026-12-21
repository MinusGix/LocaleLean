/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
module

public import Mathlib.Data.Set.Countable
public import Mathlib.Logic.Function.Basic


/-! # Amalgamating cylinders in a wide cube

Fix a class of small coordinate sets closed under countable searches.
If each of countably many collections of countably supported cylinders
meets every small zero neighborhood, their intersection does too.
The size bound is implemented by well-founded countably branching trees.
This avoids assumptions on cardinal arithmetic.
-/

@[expose] public section

namespace LocaleLean.Integration.WideCube
noncomputable section

/-- Codes for the countably many outputs of a search on a sequence
of previously available coordinates, with arbitrary Boolean labels. -/
inductive Code
  | root
  | side (b : Bool) (i : Code)
  | step (n : ℕ) (t : ℕ → Code) (b : ℕ → Bool) (j : ℕ)

abbrev Index := Set Code
abbrev Cube := Index → Bool
def origin : Cube := fun _ => false

def Small (S : Set Index) : Prop := ∃ k : Code → Index, S ⊆ Set.range k

theorem Small.range (k : Code → Index) : Small (Set.range k) := ⟨_,Set.Subset.rfl⟩

theorem Small.missing {S : Set Index} (h : Small S) : ∃ i, i ∉ S := by
  obtain ⟨k,hk⟩ := h
  by_contra! bad
  exact Function.cantor_surjective k (fun i => hk (bad i))

theorem Small.union {S T : Set Index} (h : Small S) (k : Small T) : Small (S ∪ T) := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨t,ht⟩ := k
  let f : Code → Index
    | .side false i => s i
    | .side true i => t i
    | _ => ∅
  refine ⟨f,fun i hi => ?_⟩
  rcases hi with a|a
  · obtain ⟨j,rfl⟩ := hs a
    exact ⟨.side false j,rfl⟩
  obtain ⟨j,rfl⟩ := ht a
  exact ⟨.side true j,rfl⟩

theorem small_of_countable {S : Set Index} (h : S.Countable) : Small S := by
  obtain ⟨t,eq⟩ := (h.insert ∅).exists_eq_range (Set.insert_nonempty _ _)
  let f : Code → Index
    | .step n _ _ _ => t n
    | _ => ∅
  refine ⟨f,fun i hi => ?_⟩
  obtain ⟨n,rfl⟩ := eq.subset (Set.mem_insert_of_mem ∅ hi)
  exact ⟨.step n (fun _ => .root) (fun _ => false) 0,rfl⟩

private def run (search : ℕ → (ℕ → Index) → (ℕ → Bool) → ℕ → Index) : Code → Index
  | .root => ∅
  | .side _ _ => ∅
  | .step n t b j => search n (fun i => run search (t i)) b j

variable (P : ℕ → Cube → Set Index → Prop)

/-- A small set of coordinates closed under finding witnesses.
Specify a countable list of coordinates and their desired values.
A cylinder need only agree where its support overlaps the list. -/
private theorem hull :
    ∃ S : Set Index, Small S ∧ ∅ ∈ S ∧
      ∀ (n : ℕ) (d : Set Index) (x : Cube), d.Countable → d.Nonempty → d ⊆ S →
        (∃ y t, Set.Countable t ∧ P n y t ∧ Set.EqOn y x (t ∩ d)) →
        ∃ y t, Set.Countable t ∧ P n y t ∧ Set.EqOn y x (t ∩ d) ∧ t ⊆ S := by
  have get (n : ℕ) (u : ℕ → Index) (v : ℕ → Bool) :
      ∃ r : ℕ → Index, (∃ y t, Set.Countable t ∧ P n y t ∧ ∀ i, u i ∈ t → y (u i) = v i) →
        ∃ y t, Set.Countable t ∧ P n y t ∧ (∀ i, u i ∈ t → y (u i) = v i) ∧
          t ⊆ Set.range r := by
    by_cases h : ∃ y t, Set.Countable t ∧ P n y t ∧ ∀ i, u i ∈ t → y (u i) = v i
    · obtain ⟨y,t,c,h,m⟩ := h
      obtain ⟨r,e⟩ := (c.insert ∅).exists_eq_range (Set.insert_nonempty _ _)
      exact ⟨r,fun _ => ⟨y,t,c,h,m,(Set.subset_insert _ _).trans e.subset⟩⟩
    exact ⟨fun _ => ∅,fun e => (h e).elim⟩
  choose search spec using get
  refine ⟨_,Small.range (run search),⟨.root,rfl⟩,?_⟩
  rintro n d x cd ne sub ⟨y,t,c,h,e⟩
  obtain ⟨u,rfl⟩ := cd.exists_eq_range ne
  choose a ha using fun i => sub (Set.mem_range_self (f := u) i)
  obtain ⟨z,w,cw,p,r,m⟩ := spec n u (x ∘ u)
    ⟨y,t,c,h,fun i mem => e ⟨mem,Set.mem_range_self i⟩⟩
  refine ⟨z,w,cw,p,?_,?_⟩
  · rintro _ ⟨hw,i,rfl⟩
    exact r i hw
  intro j hj
  obtain ⟨k,rfl⟩ := m hj
  refine ⟨.step n a (x ∘ u) k,?_⟩
  change search n (fun i => run search (a i)) (x ∘ u) k = _
  rw [show (fun i => run search (a i)) = u from funext ha]


private structure Stage (S R K : Set Index) where
  d : Set Index
  x : Cube
  ct : d.Countable
  sub : d ⊆ S
  fixed : R ⊆ d
  zero : Set.EqOn x origin R
  seed : Set.EqOn x origin K

/-- Countably many collections of cylinders can be met simultaneously
near the origin, even when the specified zero neighborhood is large
enough to contain the result of a countably branching search. -/
theorem amalgamate (K : Set Index) (dense : ∀ n S, Small S →
    ∃ x t, Set.Countable t ∧ P n x t ∧ Set.EqOn x origin (S ∪ K)) :
    ∃ x, Set.EqOn x origin K ∧
      ∀ n, ∃ y t, Set.Countable t ∧ P n y t ∧ Set.EqOn x y t := by
  classical
  let Q (n : ℕ) (x : Cube) (t : Set Index) := P n x t ∧ Set.EqOn x origin K
  obtain ⟨S,sm,root,find⟩ := hull Q
  choose w t c good zeros using fun n => dense n S sm
  let R := insert (∅ : Index) (⋃ n, t n ∩ S)
  have ct : R.Countable :=
    (Set.countable_iUnion fun n => (c n).mono Set.inter_subset_left).insert _
  have sub : R ⊆ S := Set.insert_subset root
    (Set.iUnion_subset fun _ => Set.inter_subset_right)
  let start : Stage S R K := ⟨R,origin,ct,sub,Set.Subset.rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  have advance (n : ℕ) (a : Stage S R K) :
      ∃ b : Stage S R K, a.d ⊆ b.d ∧ Set.EqOn b.x a.x a.d ∧
        ∃ y u, Set.Countable u ∧ P n y u ∧ u ⊆ b.d ∧ Set.EqOn b.x y u := by
    have e : Set.EqOn (w n) a.x (t n ∩ a.d) := by
      intro i hi
      have iS := a.sub hi.2
      have iR : i ∈ R := Set.mem_insert_of_mem _
        (Set.mem_iUnion.mpr ⟨n,hi.1,iS⟩)
      exact (zeros n (Or.inl iS)).trans (a.zero iR).symm
    obtain ⟨y,u,cu,⟨p,z⟩,eq,us⟩ := find n a.d a.x a.ct
      ⟨∅,a.fixed (Set.mem_insert _ _)⟩ a.sub ⟨w n,t n,c n,
        ⟨good n,(zeros n).mono Set.subset_union_right⟩,e⟩
    let v : Cube := fun i => if i ∈ a.d then a.x i else y i
    have old : Set.EqOn v a.x a.d := fun _ h => ite_eq_left h
    have new : Set.EqOn v y u := by
      intro i hi
      by_cases d : i ∈ a.d
      · exact (old d).trans (eq ⟨hi,d⟩).symm
      exact ite_eq_right d
    have vz : Set.EqOn v origin K := by
      intro i hi
      by_cases d : i ∈ a.d
      · exact (old d).trans (a.seed hi)
      exact (ite_eq_right d).trans (z hi)
    exact ⟨⟨a.d ∪ u,v,a.ct.union cu,Set.union_subset a.sub us,
      a.fixed.trans Set.subset_union_left,(old.mono a.fixed).trans a.zero,vz⟩,
      Set.subset_union_left,old,y,u,cu,p,Set.subset_union_right,new⟩
  choose step spec using advance
  let f : ℕ → Stage S R K := Nat.rec start step
  have inc : Monotone (fun i => (f i).d) := monotone_nat_of_le_succ fun i => (spec i (f i)).1
  have agree {i j : ℕ} (le : i ≤ j) : Set.EqOn (f j).x (f i).x (f i).d := by
    induction j,le using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ j l ih => exact (((spec j (f j)).2.1).mono (inc l)).trans ih
  let x : Cube := fun i => if h : ∃ n, i ∈ (f n).d then (f h.choose).x i else origin i
  have limit (n : ℕ) : Set.EqOn x (f n).x (f n).d := by
    intro i hi
    have h : ∃ n, i ∈ (f n).d := ⟨n,hi⟩
    rw [show x i = (f h.choose).x i from dite_eq_left h]
    rcases le_total n h.choose with l|l
    · exact agree l hi
    exact (agree l h.choose_spec).symm
  refine ⟨x,?_,?_⟩
  · intro i hi
    by_cases h : ∃ n, i ∈ (f n).d
    · exact (limit _ h.choose_spec).trans ((f _).seed hi)
    exact dite_eq_right h
  intro n
  obtain ⟨y,u,cu,p,l,e⟩ := (spec n (f n)).2.2
  exact ⟨y,u,cu,p,((limit (n+1)).mono l).trans e⟩

end
end LocaleLean.Integration.WideCube
