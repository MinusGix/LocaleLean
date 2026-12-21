/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.AdditiveEvaluation

/-! # All σ-locale maps from additive data

An additive map between valuation spaces is a pushforward exactly
when it pulls back recovered tests on the idempotents, preserving
finite meets, and preserves probabilities and their certainties.
The action on idempotents already fixes the underlying locale map.
-/

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice NullMixtures
noncomputable section

namespace NullMixtures
variable {D E A B : Type*}

abbrev AddTests {D : Type*} (add : D → D → D) := Tests add (sameAbsorbers add)

/-- Expressed on partial orders, without selecting lattice operations. -/
structure Meets [PartialOrder A] [PartialOrder B] (g : A → B) : Prop where
  top : ∀ t, (∀ a, a ≤ t) → ∀ b, b ≤ g t
  inf : ∀ a b c, (∀ u, u ≤ c ↔ u ≤ a ∧ u ≤ b) →
    ∀ v, v ≤ g c ↔ v ≤ g a ∧ v ≤ g b

theorem Meets.iso [PartialOrder A] [PartialOrder B] (e : A ≃o B) : Meets e where
  top t h b := e.symm_apply_le.mp (h (e.symm b))
  inf a b c h v := by simp only [← e.symm_apply_le,h]

theorem Meets.comp {C : Type*} [PartialOrder A] [PartialOrder B] [PartialOrder C]
    {f : A → B} {g : B → C} (k : Meets g) (h : Meets f) : Meets (g ∘ f) :=
  ⟨fun _ e => k.top _ (h.top _ e),fun _ _ _ e => k.inf _ _ _ (h.inf _ _ _ e)⟩

theorem Meets.hom {X Y : Type*} [SigmaFrame X] [SigmaFrame Y] (g : Y →σ X) :
    Meets g where
  top t k b := by rw [top_unique (k _),g.map_top]; exact le_top
  inf a b c k v := by
    have e : c = a ⊓ b := le_antisymm (le_inf_iff.mpr ((k c).mp le_rfl))
      ((k _).mpr ⟨inf_le_left,inf_le_right⟩)
    rw [e,g.map_inf,le_inf_iff]

structure AddMap (a : D → D → D) (P : Set D) (b : E → E → E) (Q : Set E) (K : D → E)
    (g : AddTests b → AddTests a) : Prop where
  additive : ∀ p q, K (a p q) = b (K p) (K q)
  binary : ∀ p, a p p = p → ∀ y, K p ∈ vanishes y ↔ p ∈ vanishes (g y)
  meets : Meets g
  units : ∀ p ∈ P, K p ∈ Q
  certainty : ∀ p ∈ P, ∀ y, certain a (vanishes (g y)) p → certain b (vanishes y) (K p)

def IsAddMap (a : D → D → D) (P : Set D) (b : E → E → E) (Q : Set E) (K : D → E) :=
  ∃ g, AddMap a P b Q K g

end NullMixtures

namespace SigmaValuation
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
  {K : SigmaValuation X → SigmaValuation Y}
  {g : AddTests (plus (L := Y)) → AddTests (plus (L := X))}

theorem eq_on_binary {x y : X}
    (k : ∀ p : SigmaValuation X, p.plus p = p → (p x = 0 ↔ p y = 0)) : x = y := by
  have le (u : X) : x ≤ u ↔ y ≤ u := by
    let I := SigmaIdeal.principal u
    exact (SigmaIdeal.mem_principal.symm.trans I.probe_zero.symm).trans
      ((k I.probe.onOpens (idempotent_iff.mpr fun _ => I.probe_binary _)).trans
        (I.probe_zero.trans SigmaIdeal.mem_principal))
  exact le_antisymm ((le y).mpr le_rfl) ((le x).mp le_rfl)

theorem vanishes_eq (x : X) : vanishes (fromAddition X x) = atZero x :=
  Set.ext (fromAddition_zero x)

theorem of_addMap (h : AddMap plus (units X) plus (units Y) K g) :
    ∃ f : Y →σ X, ∀ p y, K p y = p (f y) := by
  let a := fromAddition X
  let b := fromAddition Y
  let u : Y → X := a.symm ∘ g ∘ b
  have me : Meets u := (Meets.iso a.symm).comp (h.meets.comp (Meets.iso b))
  have z (y : Y) : vanishes (g (b y)) = atZero (u y) := by
    rw [← vanishes_eq]
    exact congrArg vanishes (a.apply_symm_apply _).symm
  have ev (y : Y) : Calibrated plus (units X) (atZero (u y)) (fun p => K p y) := by
    refine ⟨fun p q => by rw [h.additive,plus_apply],fun p k => ?_,fun p m r => ?_⟩
    · have e := h.binary p k (fromAddition Y y)
      rw [vanishes_eq,z] at e
      exact e
    have t := h.certainty p m (b y)
    rw [z,show vanishes (b y) = atZero y from vanishes_eq _] at t
    exact (certain_iff (h.units p m)).mp (t r)
  have e (p y) : K p y = p (u y) := (ev y).identify p
  have top : u ⊤ = ⊤ := top_unique (me.top _ (fun _ => le_top) _)
  have inf (y z : Y) : u (y ⊓ z) = u y ⊓ u z := by
    have k := me.inf y z (y ⊓ z) (fun _ => le_inf_iff)
    exact le_antisymm (le_inf_iff.mpr ((k _).mp le_rfl)) ((k _).mpr ⟨inf_le_left,inf_le_right⟩)
  have bot : u ⊥ = ⊥ := eq_on_binary fun p _ => by rw [← e,p.map_bot,(K p).map_bot]
  have count (s : ℕ → Y) : u (σSup s) = σSup (fun i => u (s i)) := by
    apply eq_on_binary
    intro p _
    simp only [← e,zero_σSup]
  exact ⟨⟨⟨⟨u,inf⟩,top⟩,bot,count⟩,e⟩

theorem addMap_of_hom (f : Y →σ X) (e : ∀ p y, K p y = p (f y)) :
    IsAddMap plus (units X) plus (units Y) K := by
  let a := fromAddition X
  let b := fromAddition Y
  let g := a ∘ f ∘ b.symm
  have v (y) : vanishes (g (b y)) = atZero (f y) := by
    simp only [g,Function.comp_apply,b.symm_apply_apply]
    exact vanishes_eq _
  have m (p) (k : p ∈ units X) : K p ∈ units Y := by
    have t := (show p.IsProbabilityValuation from k).measure_top
    exact ⟨by rw [e,f.map_top,t]⟩
  refine ⟨g,fun p q => SigmaValuation.ext fun y => ?_,?_,
    (Meets.iso a).comp ((Meets.hom f).comp (Meets.iso b.symm)),m,?_⟩
  · rw [e,plus_apply,plus_apply,e,e]
  · intro p _ z
    obtain ⟨y,rfl⟩ := b.surjective z
    rw [v,show vanishes (b y) = atZero y from vanishes_eq _]
    exact iff_of_eq (congrArg (· = 0) (e p y))
  intro p k z
  obtain ⟨y,rfl⟩ := b.surjective z
  rw [v,show vanishes (b y) = atZero y from vanishes_eq _,certain_iff k,certain_iff (m p k),e]
  exact id

theorem hom_eq_of_idempotents {f g : Y →σ X}
    (k : ∀ p : SigmaValuation X, p.plus p = p → ∀ y, p (f y) = 0 ↔ p (g y) = 0) :
    f = g := SigmaFrameHom.ext fun y => eq_on_binary fun p m => k p m y

theorem addMap_iff :
    IsAddMap plus (units X) plus (units Y) K ↔ ∃! f : Y →σ X, ∀ p y, K p y = p (f y) := by
  refine ⟨?_,fun ⟨f,e,_⟩ => addMap_of_hom f e⟩
  rintro ⟨g,h⟩
  obtain ⟨f,e⟩ := of_addMap h
  exact ⟨f,e,fun t w => hom_eq_of_idempotents fun p _ y => by rw [← e,← w]⟩

end SigmaValuation
end
