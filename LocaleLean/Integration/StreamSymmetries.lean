/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.StreamAction

/-! # Classical characterization of the random region automorphisms

A pair of stream maps, inverse to one another modulo the ideal of
closed nulls, gives a symmetry exactly when both preserve that ideal
by inverse images and pull open sets back to Gδ sets modulo the ideal.
There is no need to postulate preservation of the measure class.
-/

namespace CantorSpace.ClosedNull
open TopologicalSpace MeasureTheory Filter NoAlarm NullPieces SigmaSublocale
noncomputable section
local notation "Ω" => ℕ → Bool
local notation "V" => Opens Ω
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale RandomOpens
local notation "m" => cantorMeasure
local notation "μ" => randomValuation

/-- Both clauses refer only to ordinary streams and the closed-null ideal. -/
structure Admissible (f : Ω → Ω) : Prop where
  small : Tendsto f large large
  opens : ∀ U : V, ∃ B : Set Ω, IsGδ B ∧ f ⁻¹' (U : Set Ω) =ᶠ[large] B

/-- All conditions on the right are classical. Elements in each direction
may be modified on any member of the closed-null ideal. -/
def Reversible (f : Ω → Ω) : Prop :=
  Admissible f ∧ ∃ g : Ω → Ω, Admissible g ∧
    (g ∘ f) =ᶠ[large] id ∧ (f ∘ g) =ᶠ[large] id

variable {f g : Ω → Ω} {e d : L ≃o L}

theorem Represents.admissible (h : Represents f e) : Admissible f := by
  refine ⟨h.tendsto,fun U => ?_⟩
  obtain ⟨t,eq,_⟩ := h.opens U
  exact ⟨_,t.gdelta,eq⟩

theorem Represents.reversible (h : Represents f e) : Reversible f := by
  obtain ⟨g,_,k⟩ := exists_borel e.symm
  exact ⟨h.admissible,g,k.admissible,h.inverse k,k.inverse h⟩

/-- Two classical representatives give the same symmetry exactly when
they agree modulo the closed-null ideal, simultaneously in all bits. -/
theorem Represents.eq_iff (h : Represents f e) (k : Represents g d) :
    e = d ↔ f =ᶠ[large] g := by
  rw [← h.pulls.eq_iff k.pulls]
  exact DFunLike.coe_injective.eq_iff.symm

namespace Admissible
variable (h : Admissible f)
include h

theorem preimage_gdelta {A : Set Ω} (a : IsGδ A) :
    ∃ B : Set Ω, IsGδ B ∧ f ⁻¹' A =ᶠ[large] B := by
  obtain ⟨u,ou,rfl⟩ := a.eq_iInter_nat
  choose b gd eq using fun i => h.opens ⟨u i,ou i⟩
  rw [Set.preimage_iInter]
  exact ⟨_,IsGδ.iInter gd,EventuallyEqSet.countable_iInter eq⟩

local notation "G" => {Z : L // IsGDelta Z}

theorem exists_image (z : G) :
    ∃ w : G, ∀ A, Rep A z.val → Rep (f ⁻¹' A) w.val := by
  obtain ⟨s,eq⟩ := Test.onto z
  obtain ⟨b,gd,v⟩ := h.preimage_gdelta s.gdelta
  let t : Test := ⟨b,gd⟩
  refine ⟨t.realize,fun A a => ⟨t,?_,rfl⟩⟩
  have sub : A =ᶠ[large] s.carrier := (a.eq_iff s.rep).mp (congrArg Subtype.val eq).symm
  exact (eventuallyEqSet_iff.mpr (h.small.eventually sub.mem_iff)).trans v

omit h in
def pull (h : Admissible f) (z : G) : G := (h.exists_image z).choose

theorem pull_rep (z : G) {A : Set Ω} (a : Rep A z.val) :
    Rep (f ⁻¹' A) (h.pull z).val := (h.exists_image z).choose_spec A a

theorem mono : Monotone h.pull := by
  intro z w le
  obtain ⟨A,a⟩ := Rep.exists_set z.property
  obtain ⟨B,b⟩ := Rep.exists_set w.property
  exact ((h.pull_rep z a).le_iff (h.pull_rep w b)).mpr
    (h.small.eventually ((a.le_iff b).mp le))

theorem cancel (k : Admissible g) (eq : (g ∘ f) =ᶠ[large] id) (z : G) :
    h.pull (k.pull z) = z := by
  obtain ⟨A,a⟩ := Rep.exists_set z.property
  exact Subtype.ext (((h.pull_rep _ (k.pull_rep z a)).eq_iff a).mpr (eq.preimage A))

omit h in
def action (h : Admissible f) (k : Admissible g)
    (l : (g ∘ f) =ᶠ[large] id) (r : (f ∘ g) =ᶠ[large] id) : G ≃o G where
  toFun := h.pull
  invFun := k.pull
  left_inv := k.cancel h r
  right_inv := h.cancel k l
  map_rel_iff' := by
    intro a b
    exact ⟨fun le => by
      have t : k.pull (h.pull a) ≤ k.pull (h.pull b) := k.mono le
      rwa [k.cancel h r,k.cancel h r] at t,fun le => h.mono le⟩

theorem represents (k : Admissible g) (l : (g ∘ f) =ᶠ[large] id) (r : (f ∘ g) =ᶠ[large] id) :
    Represents f ((gdeltaBasis random_fitted).extend (gdeltaBasis random_fitted)
      (h.action k l r)) := by
  intro i
  let z : G := ⟨openSub (bit i),gdelta_of_complemented random_fitted
    ⟨_,openSub_isCompl_closedSub _⟩⟩
  have a : Rep {x : Ω | x i = true} z.val := Represents.identity i
  have eq := (gdeltaBasis random_fitted).extend_apply (gdeltaBasis random_fitted)
    (h.action k l r) z
  exact eq.symm ▸ h.pull_rep z a

end Admissible

/-- Classification with no sublocale operations in the test on f. -/
theorem reversible_iff (f : Ω → Ω) : Reversible f ↔ ∃! e : L ≃o L, Represents f e := by
  constructor
  · rintro ⟨h,g,k,l,r⟩
    exact ⟨_,h.represents k l r,fun _ t =>
      (t.eq_iff (h.represents k l r)).mpr Filter.EventuallyEq.rfl⟩
  rintro ⟨_,h,_⟩
  exact h.reversible

end
end CantorSpace.ClosedNull
