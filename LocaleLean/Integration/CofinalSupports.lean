/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ExactProduct
import LocaleLean.Integration.NullCardinals

/-! # The coinitial order of exact supersets of the residual part

Read the supersets in reverse order. There is a cofinal embedded
copy of the countable subsets. Its left adjoint reports precisely
the coordinates on which an exact superset omits some part.
-/

abbrev Order.CountableSubsets (ι : Type*) := {S : Set ι // S.Countable}

open Order Cardinal SigmaSublocale
universe u
noncomputable section
namespace Order.CutFamily
variable {X : Type u} [SigmaFrame X] {Y Z : SigmaSublocale X} {ι : Type u}
  (f : CutFamily Y ι)
local notation "L" => SigmaSublocale X
variable (fit : IsFitted X) (y : Y.IsGDelta) {μ : SigmaValuation X}
  (n : μ.outerSub Y = 0)
local notation "Q" => (Set.Elem (SigmaValuation.exactAbove μ (CutFamily.rest f)))ᵒᵈ
local notation "W" => CountableSubsets ι

def report (x : Q) : W :=
  ⟨_,f.countable_missed x.ofDual.val.property x.ofDual.property⟩

def exclude (fit : IsFitted X) (y : Y.IsGDelta) (n : μ.outerSub Y = 0) (I : W) : Q :=
  OrderDual.toDual ⟨⟨⟨_,le_zero_iff.mp ((μ.outerSub_mono (f.omit_le I.val)).trans_eq n)⟩,
    (f.omit_exact_iff fit y _).mpr I.property⟩,f.omit_rest _⟩

theorem report_monotone : Monotone (f.report (μ := μ)) :=
  fun _ _ l _ h a => h (a.trans l)

include fit y n in
theorem adjoint : GaloisConnection f.report (f.exclude fit y n) :=
  fun x _ => (f.omit_iff x.ofDual.property).symm

theorem report_exclude (I : W) : f.report (f.exclude fit y n I) = I :=
  Subtype.ext (f.missed_omit I.val)

def cofinalCopy (fit : IsFitted X) (y : Y.IsGDelta) (n : μ.outerSub Y = 0) : W ↪o Q :=
  OrderEmbedding.ofMapLEIff (f.exclude fit y n)
    (fun _ _ => (f.omit_compare _ _))

def upperTukey (fit : IsFitted X) (y : Y.IsGDelta) (n : μ.outerSub Y = 0) : TukeyPair Q W :=
  ⟨f.report,f.exclude fit y n,fun x I => (f.adjoint fit y n x I).mp⟩

def lowerTukey (fit : IsFitted X) (y : Y.IsGDelta) (n : μ.outerSub Y = 0) : TukeyPair W Q :=
  ⟨f.exclude fit y n,f.report,fun I _ l => (f.report_exclude fit y n I).ge.trans
    (f.report_monotone l)⟩

include fit y n in
theorem coinitiality : Order.cof Q = Order.cof W :=
  le_antisymm (f.upperTukey fit y n).cof_le (f.lowerTukey fit y n).cof_le

end Order.CutFamily
end
