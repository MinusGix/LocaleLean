/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.MeasureAlgebra
import LocaleLean.Integration.MarkedOpens

/-! # Canonical comparison with Borel events modulo null sets

The isomorphism is fixed by the classes of opens. The same classical
algebra works after taking Ran or adjoining any family of signed prices.
-/

open scoped LocaleIntegral
namespace LocaleLean.Integration
open MeasureTheory TopologicalSpace Conditioning SigmaCompleteLattice SigmaValuation
open SigmaSublocale (IsFitted)
noncomputable section
universe u v

namespace MeasureAlgebra
variable {Ω : Type u} [MeasurableSpace Ω] [TopologicalSpace Ω] [BorelSpace Ω]
  (m : Measure Ω) [IsFiniteMeasure m] (fit : IsFitted (Opens Ω))

/-- The canonical measured Boolean σ-isomorphism for fitted Borel opens.
On regular second-countable spaces use `RegularFitted.isFitted_opens`. -/
def borelEquiv : Full (ofMeasure m) fit ≃o MeasureAlgebra m :=
  (borelPresentation m).equiv fit

@[simp] theorem borelEquiv_open (U : Opens Ω) :
    borelEquiv m fit (step (ofMeasure m) fit U) = classOf m U U.isOpen.measurableSet :=
  (borelPresentation m).comparison_step fit U

@[simp] theorem borelEquiv_mass (A) :
    law m (borelEquiv m fit A) = fullLaw (ofMeasure m) fit A :=
  (borelPresentation m).comparison_mass fit A

theorem borelEquiv_join (f : ℕ → Full (ofMeasure m) fit) :
    borelEquiv m fit (σSup f) = σSup (fun n => borelEquiv m fit (f n)) :=
  ((borelPresentation m).comparison fit).map_σSup f

theorem borelEquiv_compl {A B : Full (ofMeasure m) fit} (c : IsCompl A B) :
    borelEquiv m fit B = (borelEquiv m fit A)ᶜ :=
  (map_compl_pair ((borelPresentation m).comparison fit) c).right_unique isCompl_compl

theorem borelEquiv_unique (k : Full (ofMeasure m) fit →σ MeasureAlgebra m)
    (e : ∀ U : Opens Ω, k (step (ofMeasure m) fit U) = classOf m U U.isOpen.measurableSet) :
    ∀ A, k A = borelEquiv m fit A :=
  DFunLike.congr_fun ((borelPresentation m).comparison_unique fit k e)

/-- The marked event classes are precisely those with an open representative. -/
theorem marked_iff {s : Set Ω} (hs : MeasurableSet s) :
    classOf m s hs ∈ (borelPresentation m).marking ↔
      ∃ U : Opens Ω, (U : Set Ω) =ᵐ[m] s := by
  change (∃ U : Opens Ω, classOf m U U.isOpen.measurableSet = classOf m s hs) ↔ _
  exact exists_congr fun U => classOf_eq_iff m _ _

/-- Ran consists of exactly the marked part of the classical algebra. -/
def ranEquivMarked : (Random.ran (ofMeasure m)).Quotient ≃o (borelPresentation m).marking :=
  (borelPresentation m).recover_random fit

/-- Completing Ran and completing the original opens yield the very same event algebra. -/
def fromRandom :
    Full (Random.quotientValuation (ofMeasure m) fit)
      (fitted_quotient fit (Random.ran (ofMeasure m))) ≃o MeasureAlgebra m :=
  ((borelPresentation m).random fit).equiv _

@[simp] theorem fromRandom_open (U : Opens Ω) :
    fromRandom m fit (step (Random.quotientValuation (ofMeasure m) fit) _
      (SigmaSublocale.Quotient.mk _ U)) = classOf m U U.isOpen.measurableSet :=
  ((borelPresentation m).random fit).comparison_step _ _

/-- Arbitrary intermediate choices of prices also give the same final algebra. -/
def afterPrices {ι : Type v} (s : ι → L¹ₗ (ofMeasure m)) :
    Full (Conditioning.law fit s) (fitted fit s) ≃o MeasureAlgebra m :=
  ((borelPresentation m).refine fit s).equiv _

@[simp] theorem afterPrices_open {ι : Type v} (s : ι → L¹ₗ (ofMeasure m)) (U : Opens Ω) :
    afterPrices m fit s (step _ _ (base fit s U)) = classOf m U U.isOpen.measurableSet :=
  (((borelPresentation m).refine fit s).comparison_step _ _).trans
    ((borelPresentation m).refine_base fit s U)

include fit in
/-- Transport the pointfree normal form back to ordinary measurable sets. -/
theorem ae_countable_closed {s : Set Ω} (hs : MeasurableSet s) :
    ∃ F : ℕ → Set Ω, (∀ n, IsClosed (F n)) ∧ (⋃ n, F n) =ᵐ[m] s := by
  obtain ⟨A, ha⟩ := (borelEquiv m fit).surjective (classOf m s hs)
  obtain ⟨U, V, c, rfl⟩ :=
    (space_covers fit (SignedLayer.event (ofMeasure m))).normal_form
      (law_faithful fit _) (step_decides _ fit) A
  let F := fun n => (U n : Set Ω)ᶜ
  have hf (n) : IsClosed (F n) := (U n).isOpen.isClosed_compl
  refine ⟨F, hf, (classOf_eq_iff m (MeasurableSet.iUnion fun n => (hf n).measurableSet) hs).mp ?_⟩
  rw [classOf_iUnion m F (fun n => (hf n).measurableSet), ← ha, borelEquiv_join]
  refine congrArg σSup (funext fun n => ?_)
  have eq := borelEquiv_compl m fit (c n)
  rw [borelEquiv_open, compl_classOf] at eq
  exact eq.symm

end MeasureAlgebra
end
end LocaleLean.Integration
