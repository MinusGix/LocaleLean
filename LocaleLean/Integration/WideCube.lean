/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CountableAmalgamation
import LocaleLean.Integration.ActualEvents
import LocaleLean.Integration.TonelliPoint

/-! # Neighborhoods of the origin with a prescribed set of fixed coordinates

Take the Boolean σ-frame of all sets of bit arrays depending on
countably many coordinates. A region is accepted if it contains
every evaluation point with the prescribed zeros and a small family
of additional zeros. Acceptance respects countable region joins by
the countable amalgamation lemma.
-/

namespace LocaleLean.Integration.WideCube
open SigmaSublocale SigmaCompleteLattice SigmaValuation
open scoped ENNReal
noncomputable section

/-- Events with countable support. The condition does not require
the set of allowed values on that support to be Borel. -/
def Events := {A : Set Cube // ∃ S : Set Index, S.Countable ∧
  ∀ ⦃x y : Cube⦄, Set.EqOn x y S → (x ∈ A ↔ y ∈ A)}

instance : PartialOrder Events := inferInstanceAs (PartialOrder (Subtype _))

instance : SigmaFrame Events where
  inf A B := ⟨A.val ∩ B.val,by
    obtain ⟨S,c,h⟩ := A.property
    obtain ⟨T,d,k⟩ := B.property
    exact ⟨S ∪ T,c.union d,fun _ _ e =>
      and_congr (h (e.mono Set.subset_union_left)) (k (e.mono Set.subset_union_right))⟩⟩
  sup A B := ⟨A.val ∪ B.val,by
    obtain ⟨S,c,h⟩ := A.property
    obtain ⟨T,d,k⟩ := B.property
    exact ⟨S ∪ T,c.union d,fun _ _ e =>
      or_congr (h (e.mono Set.subset_union_left)) (k (e.mono Set.subset_union_right))⟩⟩
  top := ⟨Set.univ,∅,Set.countable_empty,fun _ _ _ => Iff.rfl⟩
  bot := ⟨∅,∅,Set.countable_empty,fun _ _ _ => Iff.rfl⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ h k := Set.subset_inter h k
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ h k := Set.union_subset h k
  le_top _ := Set.subset_univ _
  bot_le _ := Set.empty_subset _
  σSup f := ⟨⋃ i, (f i).val,by
    choose S c h using fun i => (f i).property
    refine ⟨⋃ i, S i,Set.countable_iUnion c,?_⟩
    intro x y e
    simp only [Set.mem_iUnion]
    exact exists_congr fun i => h i (e.mono (Set.subset_iUnion S i))⟩
  le_σSup f n := Set.subset_iUnion (fun i => (f i).val) n
  σSup_le _ _ h := Set.iUnion_subset h
  inf_σSup_le A f := (Set.inter_iUnion A.val (fun i => (f i).val)).le

def negative (a : Events) : Events := ⟨a.valᶜ,by
  obtain ⟨s,c,h⟩ := a.property
  exact ⟨s,c,fun _ _ e => not_congr (h e)⟩⟩

theorem boolean : ComplementedLattice Events where
  exists_isCompl a := ⟨negative a,IsCompl.of_eq (Subtype.ext (Set.inter_compl_self a.val))
    (Subtype.ext (Set.union_compl_self a.val))⟩

theorem fitted : IsFitted Events := Conditioning.fitted_boolean boolean

def point (x : Cube) : Point Events where
  toFun a := x ∈ a.val
  map_bot' := rfl
  map_top' := rfl
  map_inf' _ _ := rfl
  map_σSup' _ := propext (Set.mem_iUnion.trans (Point.σSup_prop_iff _).symm)

abbrev Region := SigmaSublocale Events

/-- Every array in the indicated zero neighborhood belongs to the region. -/
def Contains (K : Set Index) (Z : Region) : Prop :=
  ∀ x : Cube, Set.EqOn x origin K → kernel (point x) ≤ Z

/-- Fix D and allow the neighborhood to prescribe some extra zeros. -/
def Accepts (D : Set Index) (Z : Region) : Prop :=
  ∃ K, Small K ∧ Contains (K ∪ D) Z

theorem accepts_mono {D} {A B : Region} (h : Accepts D A) (l : A ≤ B) : Accepts D B := by
  obtain ⟨k,s,p⟩ := h
  exact ⟨k,s,fun x e => (p x e).trans l⟩

theorem accepts_inf (D : Set Index) (A B : Region) :
    Accepts D (A ⊓ B) ↔ Accepts D A ∧ Accepts D B := by
  refine ⟨fun h => ⟨accepts_mono h inf_le_left,accepts_mono h inf_le_right⟩,?_⟩
  rintro ⟨⟨s,hs,p⟩,⟨t,ht,q⟩⟩
  refine ⟨s ∪ t,hs.union ht,fun x e => le_inf (p x (e.mono ?_)) (q x (e.mono ?_))⟩
  · exact Set.union_subset_union_left _ Set.subset_union_left
  exact Set.union_subset_union_left _ Set.subset_union_right

theorem accepts_open (D : Set Index) (a : Events) :
    Accepts D (openSub a) ↔ origin ∈ a.val := by
  constructor
  · rintro ⟨s,_,h⟩
    exact ((point origin).kernel_le_open_iff a).mp (h origin fun _ _ => rfl)
  intro ha
  obtain ⟨s,ct,h⟩ := a.property
  exact ⟨s,small_of_countable ct,fun x e => ((point x).kernel_le_open_iff a).mpr
    ((h (e.mono Set.subset_union_left)).mpr ha)⟩

theorem accepts_top (D : Set Index) : Accepts D ⊤ := by
  rw [← openSub_top,accepts_open]
  exact Set.mem_univ _

theorem rejects_bot (D : Set Index) : ¬ Accepts D ⊥ := by
  rw [← openSub_bot,accepts_open]
  exact Set.notMem_empty _

private theorem killed {Z : Region} {x : Cube} (h : ¬ kernel (point x) ≤ Z) :
    ∃ a : Events, x ∈ a.val ∧ Z.rel a ⊥ := by
  have e : ∃ a b, Z.rel a b ∧ x ∈ a.val ∧ x ∉ b.val := by
    by_contra! bad
    exact h (fun a b p => propext ⟨bad a b p,bad b a (Z.symm p)⟩)
  obtain ⟨a,b,r,i,j⟩ := e
  have c : b ⊓ negative b = ⊥ := Subtype.ext (Set.inter_compl_self _)
  exact ⟨a ⊓ negative b,⟨i,j⟩,by
    rw [← c]
    exact Z.inf_congr r (Z.refl _)⟩


/-- Evaluation points detect countable joins here. Intersect the
countably many witnessing events using complement and countable union. -/
theorem point_join (x : Cube) (f : ℕ → Region) :
    kernel (point x) ≤ σSup f ↔ ∃ n, kernel (point x) ≤ f n := by
  refine ⟨fun h => ?_,fun ⟨n,l⟩ => l.trans (le_σSup _ n)⟩
  by_contra! miss
  choose a mem zero using fun n => killed (miss n)
  let b := negative (σSup fun n => negative (a n))
  have bx : x ∈ b.val := by
    change x ∉ ⋃ n, (a n).valᶜ
    exact fun e => (Set.mem_iUnion.mp e).elim fun i k => k (mem i)
  have z : (σSup f).rel b ⊥ := by
    change (SigmaSublocale.sSup (Set.range f)).rel b ⊥
    rw [← SigmaSublocale.iSup_eq_sSup,iSup_rel]
    intro n
    have l : b ≤ a n := by
      intro y e
      by_contra bad
      exact e (Set.mem_iUnion.mpr ⟨n,bad⟩)
    simpa only [inf_eq_left.mpr l,inf_bot_eq] using
      (f n).inf_congr ((f n).refl b) (zero n)
  exact (show (x ∈ b.val) = False from h _ _ z).mp bx

theorem accepts_σSup (D : Set Index) (f : ℕ → Region) :
    Accepts D (σSup f) ↔ ∃ n, Accepts D (f n) := by
  refine ⟨?_,fun ⟨i,h⟩ => accepts_mono h (le_σSup f i)⟩
  rintro ⟨K,k,p⟩
  by_contra! miss
  let P (n : ℕ) (y : Cube) (t : Set Index) :=
    ∀ z, Set.EqOn z y t → ¬ kernel (point z) ≤ f n
  have dense (n : ℕ) (S : Set Index) (s : Small S) :
      ∃ x t, Set.Countable t ∧ P n x t ∧ Set.EqOn x origin (S ∪ (K ∪ D)) := by
    have h : ¬ Contains (S ∪ (K ∪ D)) (f n) :=
      fun b => miss n ⟨S ∪ K,s.union k,by rwa [Set.union_assoc]⟩
    unfold Contains at h
    push Not at h
    obtain ⟨x,e,out⟩ := h
    obtain ⟨a,ax,u⟩ := killed out
    obtain ⟨t,c,r⟩ := a.property
    refine ⟨x,t,c,fun y l le => ?_,e⟩
    exact (show (y ∈ a.val) = False from le _ _ u).mp ((r l).mpr ax)
  obtain ⟨x,e,bad⟩ := amalgamate P _ dense
  obtain ⟨n,le⟩ := (point_join x f).mp (p x e)
  obtain ⟨_,_,_,r,v⟩ := bad n
  exact r x v le

theorem accepts_sup (D : Set Index) (A B : Region) :
    Accepts D (A ⊔ B) ↔ Accepts D A ∨ Accepts D B := by
  let f : ℕ → Region := fun n => if n = 0 then A else B
  have eq : σSup f = A ⊔ B := by
    refine le_antisymm (σSup_le _ _ fun i => ?_) (sup_le (le_σSup f 0) (le_σSup f 1))
    simp only [f]
    split
    · exact le_sup_left
    exact le_sup_right
  rw [← eq,accepts_σSup]
  refine ⟨?_,fun h => h.elim (fun a => ⟨0,a⟩) (fun b => ⟨1,b⟩)⟩
  rintro ⟨n,h⟩
  simp only [f] at h
  split at h
  · exact .inl h
  exact .inr h

end
end LocaleLean.Integration.WideCube
