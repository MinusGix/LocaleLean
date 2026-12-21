/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.BooleanContinuity
import LocaleLean.SigmaSublocale.KernelPresentation

/-! # Comparison with arbitrary extensions

Every finite σ-valuation on the region lattice is bounded by the
Boolean price of its restriction to opens. Equality holds on every
complemented region. Global equality is equivalent to cocontinuity.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
open SigmaSublocale (openSub closedSub Constructible)
variable {X : Type*} [SigmaFrame X]

open SigmaSublocale (openSub_bot openSub_top openSub_mono openSub_sup openSub_inf
  inf_openSub_σSup rel_iff_restrictions)
variable {A B : SigmaSublocale X} {μ : FiniteLaw X}

section Cut

variable (ρ : SigmaValuation (SigmaSublocale X))

/-- A fixed region cuts out a law on opens, even without stability
of the region law at countable joins of arbitrary regions. -/
def openCut (A : SigmaSublocale X) : SigmaValuation X where
  toFun u := ρ (A ⊓ openSub u)
  map_bot' := by rw [openSub_bot,inf_bot_eq,ρ.map_bot]
  monotone' := fun _ _ h => ρ.mono (inf_le_inf_left _ (openSub_mono h))
  modular' := by
    intro a b
    rw [openSub_inf,openSub_sup,ρ.modular,inf_sup_left,inf_inf_inf_comm,inf_idem]
  σcontinuous' := by
    intro u h
    rw [inf_openSub_σSup,SigmaSublocale.iSup_eq_sSup]
    exact ρ.σcontinuous (f := fun i => A ⊓ openSub (u i))
      fun _ _ l => inf_le_inf_left _ (openSub_mono (h l))

theorem openCut_finite {A : SigmaSublocale X} (fin : ρ A ≠ ∞) :
    (openCut ρ A).IsFiniteValuation :=
  ⟨by change ρ (A ⊓ openSub ⊤) ≠ ∞; rwa [openSub_top,inf_top_eq]⟩

variable [ρ.IsFiniteValuation]

/-- Cutting a region law by a fixed region gives a finite law on opens. -/
def onCut (A : SigmaSublocale X) : FiniteLaw X :=
  ⟨openCut ρ A,openCut_finite ρ (ρ.measure_ne_top A)⟩

theorem onCut_apply (A : SigmaSublocale X) (x : X) :
    onCut ρ A x = ρ (A ⊓ openSub x) := rfl

theorem onCut_carrier (A : SigmaSublocale X) : (onCut ρ A).carrier ≤ A :=
  carrier_le.mpr fun a b h => congrArg ρ ((rel_iff_restrictions A a b).mp h)

theorem onCut_mono : Monotone (onCut ρ) := by
  intro A B l a b k
  simp only [onCut_apply]
  rw [ρ.modular,inf_inf_inf_comm,inf_eq_left.mpr l,inf_eq_right.mpr (openSub_mono k)]
  exact add_le_add_left (ρ.mono (sup_le (inf_le_inf_right _ l)
    (inf_le_inf_left _ (openSub_mono k)))) _

theorem onCut_le (h : ρ.onOpens = μ.val) (A : SigmaSublocale X) :
    onCut ρ A ≤ μ.part A := by
  have t : onCut ρ ⊤ = μ := by
    refine ext fun x => ?_
    rw [onCut_apply,top_inf_eq]
    exact congrArg (fun p : SigmaValuation X => p x) h
  exact le_part.mpr ⟨(onCut_mono ρ le_top).trans t.le,onCut_carrier _ _⟩

end Cut

variable {ρ : SigmaValuation (SigmaSublocale X)}

theorem finite_of_agree (h : ρ.onOpens = μ.val) : ρ.IsFiniteValuation :=
  ⟨by rw [← onOpens_top,h]; exact μ.ne_top _⟩

theorem extension_le (h : ρ.onOpens = μ.val) (A : SigmaSublocale X) :
    ρ A ≤ μ.price A := by
  have := finite_of_agree h
  simpa only [price,onCut_apply,openSub_top,inf_top_eq] using eval_le (onCut_le ρ h A) ⊤

theorem agree_compl (h : ρ.onOpens = μ.val) (c : IsCompl A B) : ρ A = μ.price A := by
  refine le_antisymm (extension_le h _) ?_
  have := finite_of_agree h
  apply (ENNReal.add_le_add_iff_right (ρ.measure_ne_top B)).mp
  refine (add_le_add_right (extension_le h B) _).trans ?_
  rw [μ.price_modular,ρ.modular,c.sup_eq_top,c.inf_eq_bot,ρ.map_bot,price_bot,
    price_top,← ρ.onOpens_top,h]

theorem agree_constructible (h : ρ.onOpens = μ.val) (c : Constructible A) :
    ρ A = μ.price A := agree_compl h (Split.choose c).pair

theorem cocontinuous_iff (h : ρ.onOpens = μ.val) :
    ρ.IsCocontinuous ↔ ∀ Z, ρ Z = μ.price Z := by
  constructor
  · intro k Z
    rw [k.boolean_price,μ.price_envelope]
    exact iInf_congr fun _ => iInf_congr fun i => agree_constructible h i.1
  intro e s d ne
  unfold IsCocontinuousOn
  simp only [e]
  exact μ.price_cocontinuous s d ne

theorem boolean_iff_extension (μ : FiniteLaw X) : μ.BooleanContinuity ↔
    ∃! ρ : SigmaValuation (SigmaSublocale X), ρ.onOpens = μ.val ∧ ρ.IsCocontinuous := by
  constructor
  · intro h
    exact ⟨h.extension,⟨h.on_opens,h.cocontinuous⟩,
      fun ρ e => SigmaValuation.ext ((cocontinuous_iff e.1).mp e.2)⟩
  rintro ⟨ρ,⟨e,k⟩,_⟩
  exact (boolean_iff_valuation μ).mpr ⟨ρ,(cocontinuous_iff e).mp k⟩

theorem ordinary_iff (μ : FiniteLaw X) :
    (∀ Z, μ.val.outerSub Z = μ.price Z) ↔ μ.val.ApproximateComplements := by
  constructor
  · intro e
    apply μ.val.approximate_iff_additive.mpr
    intro A B d
    simpa only [e,disjoint_iff.mp d,price_bot,add_zero] using
      (μ.price_modular A B).symm
  intro h
  have e : h.extension.onOpens = μ.val := SigmaValuation.ext μ.val.outerSub_openSub
  apply (cocontinuous_iff e).mp
  have := finite_of_agree e
  rintro s d ⟨i,m⟩
  exact h.cocontinuous s d ⟨i,m⟩ ⟨i,m,h.extension.measure_lt_top i⟩

end SigmaValuation.FiniteLaw
end
