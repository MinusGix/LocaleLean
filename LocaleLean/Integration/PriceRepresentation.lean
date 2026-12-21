/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ConditionalClass
import LocaleLean.Integration.BooleanPresentation

/-! # All integrable continuous functions on the hull are old prices

Every old class has a unique price. Conversely, every signed class on
the hull descends isometrically. Global sign tests on the old opens
recover pointwise inequalities on the hull, even for unfaithful laws.
-/

open scoped LocaleIntegral ENNReal
namespace LocaleLean.Integration.Conditioning
open SigmaValuation SignedLayer Reals SigmaCompleteLattice
open SigmaSublocale (IsFitted)
noncomputable section
universe u
variable {X Y : Type u} [SigmaFrame X] [SigmaFrame Y]
  {μ : SigmaValuation X} [IsFiniteValuation μ] {ν : SigmaValuation Y}
  (fit : IsFitted X)

/-- Calibration on a generating family with closed normal forms determines
even unbounded finite laws. Intermediate partial unions remain closed. -/
theorem valuation_ext_of_closed {b : X →σ Y}
    (normal : ∀ A, ∃ (U : ℕ → X) (V : ℕ → Y), (∀ n, IsCompl (b (U n)) (V n)) ∧ σSup V = A)
    {a d : SigmaValuation Y} [IsFiniteValuation a] [IsFiniteValuation d]
    (agree : ∀ U, a (b U) = d (b U)) : a = d := by
  have top := agree ⊤
  rw [b.map_top] at top
  apply SigmaValuation.ext
  intro A
  obtain ⟨U, V, hv, rfl⟩ := normal A
  have closed (n) : ∃ W, IsCompl (b W) (partialSup V n) := by
    induction n with
    | zero => exact ⟨⊤, by rw [b.map_top, partialSup_zero]; exact isCompl_top_bot⟩
    | succ n ih =>
      obtain ⟨W, hw⟩ := ih
      exact ⟨U n ⊓ W, by rw [map_inf, partialSup_succ]; exact (hv n).inf_sup hw⟩
  rw [σSup_eq_σSup_partialSup, a.σcontinuous (partialSup_mono V), d.σcontinuous (partialSup_mono V)]
  apply iSup_congr
  intro n
  obtain ⟨W, c⟩ := closed n
  apply (ENNReal.add_right_inj (a.measure_ne_top (b W))).mp
  rw [a.modular, agree, d.modular, c.sup_eq_top, c.inf_eq_bot, a.map_bot, d.map_bot, top]

theorem hull_valuation_ext {a d : SigmaValuation (Hull μ fit)}
    [IsFiniteValuation a] [IsFiniteValuation d]
    (agree : ∀ U, a (embed μ fit U) = d (embed μ fit U)) : a = d :=
  valuation_ext_of_closed ((hull_covers fit).normal_form (faithful μ fit) (complemented μ fit))
    agree

/-- Use this through an intervening report space without choosing any
representative or extending a signed integral to points. -/
def DeterminesClasses (b : X →σ Y) (ν : SigmaValuation Y) : Prop :=
  ∀ x y : L¹ₗ ν, (∀ U, x.integralOn (b U) = y.integralOn (b U)) → x = y

theorem hull_classes : DeterminesClasses (embed μ fit) (mass μ fit) := by
  have zero (x : L¹ₗ (mass μ fit)) (h : ∀ U, x.integralOn (embed μ fit U) = 0) : x = 0 := by
    induction x using Quotient.inductionOn with
    | _ p =>
      let : IsFiniteValuation (p.pos •ₗ mass μ fit) := ⟨p.pos_fin_on _⟩
      let : IsFiniteValuation (p.neg •ₗ mass μ fit) := ⟨p.neg_fin_on _⟩
      have e : p.pos •ₗ mass μ fit = p.neg •ₗ mass μ fit :=
        hull_valuation_ext fit fun U =>
          (ENNReal.toReal_eq_toReal_iff' (p.pos_fin_on _) (p.neg_fin_on _)).mp
            (sub_eq_zero.mp (h U))
      apply SignedLayer.ext
      intro V
      rw [integralOn_zero]
      change p.integralOn V = 0
      rw [IntegrablePair.integralOn, e, sub_self]
  intro x y h
  exact sub_eq_zero.mp (zero (x - y) fun U => by
    rw [← integralOnL_apply, map_sub, integralOnL_apply, integralOnL_apply, h, sub_self])

variable (b : X →σ Y) (hm : ∀ U, ν (b U) = μ U)

include hm in
theorem determines_iff_injective :
    DeterminesClasses b ν ↔ Function.Injective (expect fit b hm) := by
  constructor
  · intro h x y e
    apply h
    intro U
    rw [← expect_on fit b hm, e, expect_on]
  intro inj x y e
  apply inj
  exact SignedLayer.ext fun U => by rw [expect_on, expect_on, e]

theorem determines_iff_onto :
    DeterminesClasses b ν ↔ Function.Surjective (pullClass fit b hm) := by
  rw [determines_iff_injective fit b hm]
  constructor
  · exact fun inj y => ⟨expect fit b hm y, inj (expect_pull fit b hm _)⟩
  rintro onto x y eq
  obtain ⟨s, rfl⟩ := onto x
  obtain ⟨t, rfl⟩ := onto y
  rw [expect_pull, expect_pull] at eq
  rw [eq]

theorem pull_expect (d : DeterminesClasses b ν) (x : L¹ₗ ν) :
    pullClass fit b hm (expect fit b hm x) = x :=
  (determines_iff_injective fit b hm).mp d (expect_pull fit b hm _)

theorem version_iff_pull {x : L¹ₗ μ} {F : C Y} :
    Version b hm x F ↔ (pullClass fit b hm x).Represents F := by
  constructor
  · rintro ⟨p, rfl, r⟩
    exact r
  induction x using Quotient.inductionOn with
  | _ p => exact fun r => ⟨p, rfl, r⟩

/-- A determining refinement supports no additional signed prizes. -/
def classEquiv (d : DeterminesClasses b ν) : L¹ₗ μ ≃ₗᵢ[ℝ] L¹ₗ ν where
  toLinearMap := (pullClass fit b hm).toLinearMap
  invFun := expect fit b hm
  left_inv := expect_pull fit b hm
  right_inv := pull_expect fit b hm d
  norm_map' := norm_pullClass fit b hm

variable {b hm}
theorem Version.expect {x : L¹ₗ μ} {F : C Y} (v : Version b hm x F)
    (hF : LayerIntegrable ν F) : expect fit b hm (mk hF.parts) = x :=
  SignedLayer.ext fun U => (expect_on fit b hm _ U).trans (v.integralOn hF U)

theorem price_of_integrable {F : C (Hull μ fit)} (hF : LayerIntegrable (mass μ fit) F) :
    price fit (expect fit (embed μ fit) (mass_embed μ fit) (mk hF.parts)) = F := by
  apply Version.unique fit (faithful μ fit) (price_spec fit _)
  rw [version_iff_pull fit, pull_expect fit _ _ (hull_classes fit)]
  exact ⟨hF, rfl⟩

theorem price_integrable (x : L¹ₗ μ) : LayerIntegrable (mass μ fit) (price fit x) :=
  ((version_iff_pull fit _ _).mp (price_spec fit x)).choose

theorem exists_price_iff (F : C (Hull μ fit)) :
    (∃! x : L¹ₗ μ, price fit x = F) ↔ LayerIntegrable (mass μ fit) F := by
  constructor
  · rintro ⟨x, rfl, _⟩
    exact price_integrable fit x
  intro hF
  refine ⟨_, price_of_integrable fit hF, fun x e => ?_⟩
  subst F
  exact ((price_spec fit x).expect fit hF).symm

end
end LocaleLean.Integration.Conditioning
