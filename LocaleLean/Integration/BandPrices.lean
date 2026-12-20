/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.BandProbability

/-! # All band masses are recoverable from fair mixtures

The zero face is the orthogonal complement of the band. The same
finite certificates that read the prices of observations read all
band masses. The depth-n error is strictly less than 2^(-n).
-/

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice NullMixtures
noncomputable section


namespace NullMixtures
variable {D E : Type*} {m : D → D → D} {n : E → E → E} {F : D → E}
  {Z : Set E} {p : D} {i : ℕ} {t : ℝ}

theorem Bound.map (h : ∀ p q, F (m p q) = n (F p) (F q))
    (k : Bound m (F ⁻¹' Z) i p t) : Bound n Z i (F p) t := by
  induction k with
  | start b => exact .start b
  | step b _ ih => rw [h]; exact .step b ih

theorem Lifts.bound (l : Lifts m n F) (k : Bound n Z i (F p) t) :
    Bound m (F ⁻¹' Z) i p t := by
  suffices ∀ y, Bound n Z i y t → ∀ x, F x = y → Bound m (F ⁻¹' Z) i x t from
    this _ k p rfl
  clear k
  intro y u
  induction u with
  | start b =>
    intro x e
    exact .start (show Initial Z (F x) _ by rwa [e])
  | step b _ ih =>
    intro x e
    obtain ⟨a,c,rfl,d,f⟩ := l _ _ _ e
    exact .step (show Initial Z (F a) _ by rwa [d]) (ih c f)

theorem Lifts.value_eq (l : Lifts m n F) (h : ∀ p q, F (m p q) = n (F p) (F q))
    (Z : Set E) (p : D) : value m (F ⁻¹' Z) p = value n Z (F p) := by
  apply congrArg sInf
  apply Set.ext
  intro t
  exact exists_congr fun _ => ⟨Bound.map h,l.bound⟩

/-- The mass of a countably closed face, read from midpoints. -/
def mass (m : D → D → D) (W : Set D) (p : D) := value m (orth m W) p

end NullMixtures

namespace ProbabilityLaw
open FiniteLaw
variable {X : Type*} [SigmaFrame X] {p q r : ProbabilityLaw X}
  {W : Set (ProbabilityLaw X)} {μ ν : FiniteLaw X}

theorem pre_zero (U : Band X) :
    onBands ⁻¹' zeroSet U = (face Uᶜ).val := Set.ext fun p => onBands_zero p U

theorem value_band (U : Band X) (p : ProbabilityLaw X) :
    value mix (face Uᶜ).val p = (p.onBands U).toReal := by
  rw [← pre_zero,lifts_onBands.value_eq onBands_mix]
  exact (decisive_open U).price _

theorem mass_band (U : Band X) (p : ProbabilityLaw X) :
    mass mix (face U).val p = (p.onBands U).toReal := by
  rw [mass,← face_compl,value_band]

theorem approx_band (U : Band X) (p : ProbabilityLaw X) (n : ℕ) :
    ∃ t, Bound mix (orth mix (face U).val) n p t ∧
      (p.onBands U).toReal ≤ t ∧ t < (p.onBands U).toReal + (2⁻¹ : ℝ)^n := by
  obtain ⟨t,k,u⟩ := (decisive_open U).approx p.onBands n
  rw [← face_compl,← pre_zero]
  exact ⟨t,lifts_onBands.bound k,(price_score _).sound k,u⟩

theorem mass_region (A : SigmaSublocale X) (p : ProbabilityLaw X) :
    mass mix {q : ProbabilityLaw X | q.finite.carrier ≤ A} p =
      (p.finite.price A).toReal := by
  rw [← face_region,mass_band,onBands_apply,Band.region_price]

theorem value_zero_face (A : SigmaSublocale X) (p : ProbabilityLaw X) :
    value mix {q : ProbabilityLaw X | q.finite.price A = 0} p =
      (p.finite.price A).toReal := by
  rw [← face_not_region,value_band,onBands_apply,Band.region_price]

theorem mass_zero (k : CountableFace mix W) (p : ProbabilityLaw X) :
    mass mix W p = 0 ↔ p ∈ orth mix W := by
  obtain ⟨U,e⟩ := (faceIso X).surjective ⟨W,k⟩
  have t : (face U).val = W := congrArg Subtype.val e
  rw [← t,mass_band,← face_compl,← onBands_zero,ENNReal.toReal_eq_zero_iff,
    or_iff_left (p.onBands.val.measure_ne_top _)]

theorem mass_one (k : CountableFace mix W) (p : ProbabilityLaw X) :
    mass mix W p = 1 ↔ p ∈ W := by
  obtain ⟨U,e⟩ := (faceIso X).surjective ⟨W,k⟩
  have t : (face U).val = W := congrArg Subtype.val e
  rw [← t,mass_band,← onBands_one]
  simpa only [ENNReal.toReal_one] using
    ENNReal.toReal_eq_toReal_iff' (p.onBands.val.measure_ne_top U) ENNReal.one_ne_top

end ProbabilityLaw
end
