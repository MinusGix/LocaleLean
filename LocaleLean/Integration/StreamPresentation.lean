/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ClosedNullIdeal

/-! # Reconstruction from a quotient of ordinary Gδ sets

The input is defined using just the topology and the ordinary
fair-coin null ideal on streams. First compare null Gδ sets modulo
countable unions of closed nulls, then take countably closed upper
families, then bounded-join ideals.
-/

namespace OrderIso
variable {A B : Type*} [Preorder A] [PartialOrder B]

/-- Quotient a surjection that preserves and reflects comparisons. -/
noncomputable def ofPreorderSurjection (f : A → B) (h : ∀ a b, f a ≤ f b ↔ a ≤ b)
    (onto : Function.Surjective f) : Antisymmetrization A (· ≤ ·) ≃o B := by
  let g : Antisymmetrization A (· ≤ ·) → B := Quotient.lift
    (s := AntisymmRel.setoid A (· ≤ ·)) f
    (fun a b e => le_antisymm ((h a b).mpr e.1) ((h b a).mpr e.2))
  refine OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff g ?_) ?_
  · intro a b
    induction a using Antisymmetrization.induction_on
    induction b using Antisymmetrization.induction_on
    exact h _ _
  intro b
  obtain ⟨a,rfl⟩ := onto b
  exact ⟨toAntisymmetrization _ a,rfl⟩

end OrderIso

namespace CantorSpace.ClosedNull
open TopologicalSpace NullPieces SigmaSublocale Order NoAlarm
noncomputable section
local notation "Ω" => ℕ → Bool
local notation "V" => Opens Ω
local notation "L" => SigmaSublocale RandomOpens
local notation "m" => cantorMeasure
local notation "μ" => randomValuation

/-- Ordinary Gδ sets with comparison modulo the closed-null ideal. -/
structure Test where
  carrier : Set Ω
  gdelta : IsGδ carrier

instance : Preorder Test where
  le A B := Small (A.carrier \ B.carrier)
  le_refl A := by simp [Small.empty]
  le_trans A B C h k := by
    apply (Small.union h k).mono
    exact fun x hx => by
      by_cases mem : x ∈ B.carrier
      · exact Or.inr ⟨mem,hx.2⟩
      exact Or.inl ⟨hx.1,mem⟩

/-- The smaller classical input, requiring only sets of mass zero. -/
abbrev NullTest := {A : Test // m A.carrier = 0}

/-- The ordered quotient of all ordinary Gδ sets modulo E. -/
abbrev Classes := Antisymmetrization Test (· ≤ ·)

/-- The ordered quotient of ordinary null Gδ sets modulo E. -/
abbrev NullClasses := Antisymmetrization NullTest (· ≤ ·)

theorem class_le_iff (A B : Test) :
    toAntisymmetrization (· ≤ ·) A ≤ toAntisymmetrization (· ≤ ·) B ↔
      Small (A.carrier \ B.carrier) := Iff.rfl

theorem null_class_le_iff (A B : NullTest) :
    toAntisymmetrization (· ≤ ·) A ≤ toAntisymmetrization (· ≤ ·) B ↔
      Small (A.val.carrier \ B.val.carrier) := Iff.rfl

namespace Test

theorem presentation (A : Test) : ∃ U : ℕ → V, streams U = A.carrier := by
  obtain ⟨U,o,eq⟩ := A.gdelta.eq_iInter_nat
  exact ⟨fun i => ⟨U i,o i⟩,eq.symm⟩

def realize (A : Test) : {Z : L // IsGDelta Z} :=
  ⟨region A.presentation.choose, ⟨fun i => randomMap (A.presentation.choose i),rfl⟩⟩

theorem realize_le_iff (A B : Test) : A.realize ≤ B.realize ↔ A ≤ B := by
  change region A.presentation.choose ≤ region B.presentation.choose ↔ _
  rw [region_le_iff,A.presentation.choose_spec,B.presentation.choose_spec]
  rfl

theorem mass (A : Test) : (μ).outerSub A.realize.val = m A.carrier :=
  (region_mass A.presentation.choose).trans (congrArg m A.presentation.choose_spec)

theorem of_presentation (A : Test) {U : ℕ → V} (h : streams U = A.carrier) :
    A.realize.val = region U := by
  change region _ = _
  apply le_antisymm <;>
    rw [region_le_iff,A.presentation.choose_spec,h,Set.sdiff_self] <;>
    exact Small.empty

theorem onto : Function.Surjective realize := by
  rintro ⟨Z,U,rfl⟩
  choose W rep using fun i => randomMap_surjective (U i)
  let A : Test := ⟨streams W,isGδ_iff_eq_iInter_nat.mpr
    ⟨fun i => W i,fun i => (W i).isOpen,rfl⟩⟩
  refine ⟨A,Subtype.ext ((A.of_presentation (U := W) rfl).trans ?_)⟩
  exact congrArg SigmaSublocale.iInf (funext fun i => congrArg openSub (rep i))

end Test

/-- Every Gδ region has a representative, unique modulo the ideal. -/
def gdeltaIso : Classes ≃o {Z : L // IsGDelta Z} :=
  OrderIso.ofPreorderSurjection Test.realize Test.realize_le_iff Test.onto

theorem gdeltaIso_apply (A : Test) :
    gdeltaIso (toAntisymmetrization _ A) = A.realize := rfl

def realizeNull (A : NullTest) : (μ).exactPieces :=
  ⟨⟨A.val.realize.val, A.val.mass.trans A.property⟩, A.val.realize.property⟩

/-- Restricting to the zero slice gives exactly the isolable exceptions. -/
def exactIso : NullClasses ≃o ↥(randomValuation.exactPieces) := by
  refine OrderIso.ofPreorderSurjection realizeNull (fun A B => A.val.realize_le_iff B.val) ?_
  intro q
  obtain ⟨A,h⟩ := Test.onto (⟨q.val.val,q.property⟩ : {Z : L // IsGDelta Z})
  have eq := congrArg Subtype.val h
  have z : m A.carrier = 0 :=
    A.mass.symm.trans ((congrArg (μ).outerSub eq).trans q.val.property)
  exact ⟨⟨A,z⟩,Subtype.ext (Subtype.ext eq)⟩

theorem exactIso_apply (A : NullTest) :
    exactIso (toAntisymmetrization _ A) = realizeNull A := rfl

/-- The full null-piece order purely in terms of ordinary streams. -/
def piecesIso : Piece ≃o SigmaFilter NullClasses :=
  ((μ).exactReconstruction random_fitted).trans (SigmaFilter.congr exactIso.symm)

theorem mem_piecesIso (p : Piece) (A : NullTest) :
    toAntisymmetrization _ A ∈ (piecesIso p).val ↔ p.val ≤ A.val.realize.val := Iff.rfl

/-- Reconstruct the entire sublocale lattice from the classical null Gδ
quotient. Neither locales nor valuations enter the right-hand side. -/
def latticeIso : L ≃o BoundedJoinIdeal (SigmaFilter NullClasses) :=
  reconstruction.trans (BoundedJoinIdeal.congr piecesIso)

theorem mem_latticeIso (Z : L) (p : Piece) : piecesIso p ∈ (latticeIso Z).val ↔ p.val ≤ Z := by
  change piecesIso.symm (piecesIso p) ∈ (reconstruction Z).val ↔ _
  rw [piecesIso.symm_apply_apply,mem_reconstruction]

end
end CantorSpace.ClosedNull
