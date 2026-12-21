/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.NullSupersets
import LocaleLean.Integration.UpperIsomorphisms

/-! # Symmetries of null supersets

For two null regions the isomorphisms of upper intervals,
null supersets and exact null supersets are in canonical bijection.
If neither region contains a nonempty intersection of two regulars
these agree with the isomorphisms of the marked ambient lattices.
-/

open Order SigmaSublocale LocaleLean.Integration
noncomputable section
namespace SigmaValuation.UpperRecovery
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y] (μ : SigmaValuation X)
  (ν : SigmaValuation Y) {A : SigmaSublocale X} {B : SigmaSublocale Y}
  [μ.IsFiniteValuation] [ν.IsFiniteValuation]
  (f : Random.IsFaithful μ) (g : ClopenGenerated X)
  (a : ∀ Z : SigmaSublocale X, ¬ IsAtom Z) (b : SigmaFrame.HasCountableBasis X)
  (c : A ∈ withoutMeets Bool (SigmaSublocale X))
  (p : Random.IsFaithful ν) (q : ClopenGenerated Y)
  (d : ∀ Z : SigmaSublocale Y, ¬ IsAtom Z) (h : SigmaFrame.HasCountableBasis Y)
  (j : B ∈ withoutMeets Bool (SigmaSublocale Y))
local notation "L" => SigmaSublocale X
local notation "M" => SigmaSublocale Y

def changeOrder {P Q R S : Type*} [PartialOrder P] [PartialOrder Q] [PartialOrder R]
    [PartialOrder S] (e : P ≃o R) (i : Q ≃o S) : (R ≃o S) ≃ (P ≃o Q) where
  toFun z := e.trans (z.trans i.symm)
  invFun z := e.symm.trans (z.trans i)
  left_inv z := by
    apply OrderIso.ext
    funext x
    simp only [OrderIso.trans_apply,OrderIso.apply_symm_apply]
  right_inv z := by
    apply OrderIso.ext
    funext x
    simp only [OrderIso.trans_apply,OrderIso.symm_apply_apply]

def upperEquiv :
    (Set.Icc A ⊤ ≃o Set.Icc B ⊤) ≃ {e : L ≃o M // e A = B} :=
  IntervalWitness.extension (rare_of_withoutMeets c) (noBoundary_of_withoutMeets c)
    (basis_regions X) countableMeets_bot (hitTests_regions b).sound
    (rare_of_withoutMeets j) (noBoundary_of_withoutMeets j)
    (basis_regions Y) countableMeets_bot (hitTests_regions h).sound

theorem upperEquiv_apply (e : Set.Icc A ⊤ ≃o Set.Icc B ⊤) (x : Set.Icc A ⊤) :
    (upperEquiv b c h j e).val x.val = (e x).val :=
  IntervalWitness.extension_apply (rare_of_withoutMeets c) (noBoundary_of_withoutMeets c)
    (basis_regions X) countableMeets_bot (hitTests_regions b).sound
    (rare_of_withoutMeets j) (noBoundary_of_withoutMeets j)
    (basis_regions Y) countableMeets_bot (hitTests_regions h).sound e x

variable (z : μ.outerSub A = 0) (w : ν.outerSub B = 0)

def nullIntervals :
    (μ.nullAbove A ≃o ↥(ν.nullAbove B)) ≃ (Set.Icc A ⊤ ≃o Set.Icc B ⊤) :=
  (changeOrder (μ.aboveIso z) (ν.aboveIso w)).trans
    (μ.relativeIsoEquiv ν (Conditioning.fitted_of_clopens g)
      (Conditioning.fitted_of_clopens q) f p le_top le_top (trace μ g a b) (mem_trace μ g a b)
      (trace ν q d h) (mem_trace ν q d h))

theorem nullIntervals_apply (e : μ.nullAbove A ≃o ↥(ν.nullAbove B)) (x : μ.nullAbove A) :
    (nullIntervals μ ν f g a b p q d h z w e ⟨_,x.property,le_top⟩).val = (e x).val.val :=
  μ.relativeIsoEquiv_apply ν (Conditioning.fitted_of_clopens g)
    (Conditioning.fitted_of_clopens q) f p le_top le_top (trace μ g a b) (mem_trace μ g a b)
    (trace ν q d h) (mem_trace ν q d h) (changeOrder (μ.aboveIso z) (ν.aboveIso w) e)
    ((μ.aboveIso z).symm x)

def exactIntervals :
    (μ.exactAbove A ≃o ↥(ν.exactAbove B)) ≃ (Set.Icc A ⊤ ≃o Set.Icc B ⊤) :=
  (changeOrder (μ.aboveExactIso z (Conditioning.fitted_of_clopens g))
    (ν.aboveExactIso w (Conditioning.fitted_of_clopens q))).trans
    (μ.relativeExactIsoEquiv ν (Conditioning.fitted_of_clopens g)
      (Conditioning.fitted_of_clopens q) f p le_top le_top (trace μ g a b) (mem_trace μ g a b)
      (trace ν q d h) (mem_trace ν q d h))

theorem exactIntervals_apply (e : μ.exactAbove A ≃o ↥(ν.exactAbove B)) (x : μ.exactAbove A) :
    (exactIntervals μ ν f g a b p q d h z w e ⟨_,x.property,le_top⟩).val = (e x).val.val.val :=
  let i := μ.aboveExactIso z (Conditioning.fitted_of_clopens g)
  let y := ν.aboveExactIso w (Conditioning.fitted_of_clopens q)
  μ.relativeExactIsoEquiv_apply ν (Conditioning.fitted_of_clopens g)
    (Conditioning.fitted_of_clopens q) f p le_top le_top (trace μ g a b) (mem_trace μ g a b)
    (trace ν q d h) (mem_trace ν q d h) (changeOrder i y e) (i.symm x)

open RegularAvoidance (withoutMeets_null)

def nullEquiv : (μ.nullAbove A ≃o ↥(ν.nullAbove B)) ≃ {e : L ≃o M // e A = B} :=
  (nullIntervals μ ν f g a b p q d h
    (withoutMeets_null f g Bool c) (withoutMeets_null p q Bool j)).trans
    (upperEquiv b c h j)

theorem nullEquiv_apply (e : μ.nullAbove A ≃o ↥(ν.nullAbove B)) (x : μ.nullAbove A) :
    (nullEquiv μ ν f g a b c p q d h j e).val x.val.val = (e x).val.val :=
  (upperEquiv_apply b c h j (nullIntervals μ ν f g a b p q d h
    (withoutMeets_null f g Bool c) (withoutMeets_null p q Bool j) e)
    ⟨_,x.property,le_top⟩).trans
    (nullIntervals_apply μ ν f g a b p q d h
      (withoutMeets_null f g Bool c) (withoutMeets_null p q Bool j) e x)

def exactEquiv : (μ.exactAbove A ≃o ↥(ν.exactAbove B)) ≃ {e : L ≃o M // e A = B} :=
  (exactIntervals μ ν f g a b p q d h
    (withoutMeets_null f g Bool c) (withoutMeets_null p q Bool j)).trans
    (upperEquiv b c h j)

theorem exactEquiv_apply (e : μ.exactAbove A ≃o ↥(ν.exactAbove B)) (x : μ.exactAbove A) :
    (exactEquiv μ ν f g a b c p q d h j e).val x.val.val.val = (e x).val.val.val :=
  (upperEquiv_apply b c h j (exactIntervals μ ν f g a b p q d h
    (withoutMeets_null f g Bool c) (withoutMeets_null p q Bool j) e)
    ⟨_,x.property,le_top⟩).trans
    (exactIntervals_apply μ ν f g a b p q d h
      (withoutMeets_null f g Bool c) (withoutMeets_null p q Bool j) e x)

end SigmaValuation.UpperRecovery
end
