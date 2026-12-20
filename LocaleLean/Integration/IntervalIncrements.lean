/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PriceLayers
import LocaleLean.Measure.ApproximateComplements
import LocaleLean.Measure.SublocaleLaws

/-! # Numerical increments on an arbitrary interval

Only modularity on the interval is needed. Subtracting the price
of its bottom gives a σ-valuation, including in the degenerate
case of an infinite bottom price. The converse restores that
price on each side of the modular equation.
-/

open scoped ENNReal
open Order SigmaCompleteLattice
noncomputable section
namespace SigmaValuation
variable {X : Type*} [SigmaFrame X] {A B : SigmaSublocale X}
local notation "L" => SigmaSublocale X

/-- A local hypothesis on the ordinary outer price. -/
def ModularInterval (μ : SigmaValuation X) (A B : L) : Prop :=
  ∀ x y : Set.Icc A B, μ.outerSub x.val + μ.outerSub y.val =
    μ.outerSub (x ⊔ y).val + μ.outerSub (x ⊓ y).val

variable {μ : SigmaValuation X}

theorem ApproximateComplements.interval (h : μ.ApproximateComplements) (A B : L) :
    μ.ModularInterval A B :=
  fun x y => h.modular x.val y.val

theorem modularInterval_of_infinite (h : μ.outerSub A = ∞) (B : L) :
    μ.ModularInterval A B := by
  have e (x : Set.Icc A B) := top_unique (h.ge.trans (μ.outerSub_mono x.property.1))
  intro x y
  rw [e x,e (x ⊔ y),e y,e (x ⊓ y)]

theorem restore (μ : SigmaValuation X) (x : Set.Icc A B) :
    μ.outerSub A + (μ.outerSub x.val - μ.outerSub A) = μ.outerSub x.val :=
  add_tsub_cancel_of_le (μ.outerSub_mono x.property.1)

variable {K : Type*} [CompleteLattice K] (e : Set.Icc A B ≃o K)

theorem ModularInterval.subtract (h : μ.ModularInterval A B) (x y : Set.Icc A B) :
    μ.outerSub x.val - μ.outerSub A + (μ.outerSub y.val - μ.outerSub A) =
      μ.outerSub (x ⊔ y).val - μ.outerSub A + (μ.outerSub (x ⊓ y).val - μ.outerSub A) := by
  by_cases f : μ.outerSub A = ∞
  · simp only [f,ENNReal.sub_top]
  apply (ENNReal.add_right_inj (ENNReal.add_ne_top.mpr ⟨f,f⟩)).mp
  rw [add_add_add_comm (μ.outerSub A) _ _ _,μ.restore,μ.restore,
    add_add_add_comm (μ.outerSub A) _ _ _,μ.restore,μ.restore]
  exact h x y

def ModularInterval.increment (h : μ.ModularInterval A B) (e : Set.Icc A B ≃o K) :
    SigmaValuation K where
  toFun z := μ.outerSub (e.symm z).val - μ.outerSub A
  map_bot' := by
    have : Fact (A ≤ B) := ⟨(e.symm ⊥).property.1.trans (e.symm ⊥).property.2⟩
    rw [e.symm.map_bot,Set.Icc.coe_bot,tsub_self]
  monotone' x y m := tsub_le_tsub_right (μ.outerSub_mono (e.symm.monotone m)) _
  modular' x y := by
    rw [e.symm.map_sup,e.symm.map_inf]
    exact h.subtract _ _
  σcontinuous' f m := by
    have l := (e.symm ⊥).property.1.trans (e.symm ⊥).property.2
    have : Fact (A ≤ B) := ⟨l⟩
    change μ.outerSub (e.symm (⨆ i, f i)).val - μ.outerSub A =
      ⨆ i, μ.outerSub (e.symm (f i)).val - μ.outerSub A
    have n : Monotone (fun i => (e.symm (f i)).val) := fun _ _ b => e.symm.monotone (m b)
    rw [e.symm.map_iSup,Set.Icc.coe_iSup l,← ENNReal.iSup_sub]
    exact congrArg (· - μ.outerSub A) (μ.outerSub_σcontinuous n)

theorem ModularInterval.increment_apply (h : μ.ModularInterval A B) (x : Set.Icc A B) :
    h.increment e (e x) = μ.outerSub x.val - μ.outerSub A := by
  change μ.outerSub (e.symm (e x)).val - μ.outerSub A = _
  rw [e.symm_apply_apply]

theorem modularInterval_iff_increment (μ : SigmaValuation X) (e : Set.Icc A B ≃o K) :
    μ.ModularInterval A B ↔
      ∃! ρ : SigmaValuation K, ∀ x : Set.Icc A B, ρ (e x) = μ.outerSub x.val - μ.outerSub A := by
  constructor
  · intro h
    refine ⟨h.increment e,h.increment_apply e,fun ρ d => SigmaValuation.ext fun z => ?_⟩
    obtain ⟨x,rfl⟩ := e.surjective z
    rw [d,h.increment_apply]
  rintro ⟨ρ,d,_⟩ x y
  have p (z : Set.Icc A B) : μ.outerSub A + ρ (e z) = μ.outerSub z.val := by
    rw [d,μ.restore]
  rw [← p x,← p y,← p (x ⊔ y),← p (x ⊓ y),add_add_add_comm (μ.outerSub A) _ _ _,
    ρ.modular,← e.map_sup,← e.map_inf,add_add_add_comm (μ.outerSub A) (ρ (e (x ⊔ y))) _ _]

end SigmaValuation
end
