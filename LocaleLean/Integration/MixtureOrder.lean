/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ProbabilityDetection
import LocaleLean.Integration.Doubled

/-! # Reconstructing tests from the partition of the laws and their midpoint

Start with an abstract set of laws. Record only the midpoint operation
and whether two laws have the same observable zeros. The cone of p
consists of those q for which mixing q into p preserves its class.
Adjoin the empty set and order by reverse inclusion.
-/

open scoped ENNReal
noncomputable section
namespace NullMixtures
variable {D E X Y : Type*} [PartialOrder X] [PartialOrder Y]
variable {mix : D → D → D} {R : D → D → Prop} {Z : X → Set D}

def cone (mix : D → D → D) (R : D → D → Prop) (p : D) := {q | R p (mix p q)}

def family (mix : D → D → D) (R : D → D → Prop) :=
  insert ∅ (Set.range (cone mix R))

abbrev Logic (mix : D → D → D) (R : D → D → Prop) :=
  OrderDual ↥(family mix R)

/-- Z gives the set of laws assigning zero to each test. -/
structure Represents (mix : D → D → D) (R : D → D → Prop) (Z : X → Set D) : Prop where
  le_iff : ∀ x y, x ≤ y ↔ Z y ⊆ Z x
  image : Set.range Z = family mix R

def Inclusion (mix : D → D → D) (R : D → D → Prop) (Z : X → Set D) :=
  ∀ p q, R p (mix p q) ↔ ∀ x, p ∈ Z x → q ∈ Z x

def RepresentsAt (Z : X → Set D) (p : D) (x : X) := ∀ y, p ∈ Z y ↔ y ≤ x

theorem cone_eq (h : Inclusion mix R Z) (anti : Antitone Z)
    {p : D} {x : X} (k : RepresentsAt Z p x) :
    cone mix R p = Z x := by
  ext q
  exact ⟨fun v => (h p q).mp v x ((k x).mpr le_rfl),fun m => (h p q).mpr fun y e =>
    anti ((k y).mp e) m⟩

/-- Necessary and sufficient conditions for the formula. Every law
has a greatest zero, and every proper test occurs as such a zero. -/
theorem represents_iff [OrderTop X] (h : Inclusion mix R Z) (anti : Antitone Z) (top : Z ⊤ = ∅) :
    Represents mix R Z ↔ (∀ p, ∃ x, RepresentsAt Z p x) ∧
      (∀ x, x ≠ ⊤ → ∃ p, RepresentsAt Z p x) := by
  have self (p : D) : p ∈ cone mix R p := (h p p).mpr fun _ => id
  constructor
  · intro k
    have r {p : D} {x : X} (e : Z x = cone mix R p) : RepresentsAt Z p x := by
      intro y
      rw [k.le_iff,e]
      exact ⟨fun m _ t => (h _ _).mp t _ m,fun l => l (self p)⟩
    constructor
    · intro p
      obtain ⟨x,e⟩ := (Set.ext_iff.mp k.image (cone mix R p)).mpr
        (Or.inr (Set.mem_range_self p))
      exact ⟨x,r e⟩
    intro x n
    have m : Z x ∈ family mix R := k.image ▸ Set.mem_range_self _
    rcases m with e|⟨p,e⟩
    · exact (n (top_unique ((k.le_iff ⊤ x).mpr (e ▸ Set.empty_subset _)))).elim
    exact ⟨p,r e.symm⟩
  rintro ⟨all,onto⟩
  constructor
  · intro x y
    refine ⟨fun l => anti l,fun l => ?_⟩
    by_cases t : y = ⊤
    · rw [t]; exact le_top
    obtain ⟨p,k⟩ := onto y t
    exact (k x).mp (l ((k y).mpr le_rfl))
  ext s
  constructor
  · rintro ⟨x,rfl⟩
    by_cases t : x = ⊤
    · exact Or.inl (t ▸ top)
    obtain ⟨p,m⟩ := onto x t
    exact Or.inr ⟨p,cone_eq h anti m⟩
  rintro (e|⟨p,rfl⟩)
  · exact ⟨⊤,top.trans e.symm⟩
  obtain ⟨x,m⟩ := all p
  exact ⟨x,(cone_eq h anti m).symm⟩

def Represents.iso (h : Represents mix R Z) : X ≃o Logic mix R :=
  OrderIso.ofSurjective
    (OrderEmbedding.ofMapLEIff (fun x => OrderDual.toDual
      (⟨Z x,h.image ▸ Set.mem_range_self x⟩ : ↥(family mix R))) fun x y => (h.le_iff x y).symm)
    (by
      intro s
      obtain ⟨x,m⟩ := (Set.ext_iff.mp h.image _).mpr (OrderDual.ofDual s).property
      exact ⟨x,congrArg OrderDual.toDual (Subtype.ext m)⟩)

theorem Represents.read (h : Represents mix R Z) (x : X) :
    (OrderDual.ofDual (h.iso x)).val = Z x := rfl

end NullMixtures
end
