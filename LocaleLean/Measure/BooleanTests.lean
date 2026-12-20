/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Measure.ApproximateComplements
import LocaleLean.Measure.LawTransport

/-! # Boolean tests and uniqueness of cocontinuous extensions

A finite cocontinuous σ-valuation on the region lattice is determined
by its values on open regions, with no fittedness requirement.
The infimum over finite Boolean neighborhoods always recovers it.
-/

namespace SigmaSublocale
variable {X : Type*} [SigmaFrame X]

/-- Finite Boolean combinations of open regions. -/
inductive Constructible : SigmaSublocale X → Prop
  | opens (u : X) : Constructible (openSub u)
  | closed (u : X) : Constructible (closedSub u)
  | inf {A B} : Constructible A → Constructible B → Constructible (A ⊓ B)
  | sup {A B} : Constructible A → Constructible B → Constructible (A ⊔ B)

namespace Constructible

theorem top : Constructible (⊤ : SigmaSublocale X) := by
  rw [← openSub_top]
  exact opens _
theorem bot : Constructible (⊥ : SigmaSublocale X) := by
  rw [← openSub_bot]
  exact opens _

theorem complement {A : SigmaSublocale X} (h : Constructible A) :
    ∃ B, IsCompl A B ∧ Constructible B := by
  induction h with
  | opens u => exact ⟨_,openSub_isCompl_closedSub u,closed u⟩
  | closed u => exact ⟨_,closedSub_isCompl_openSub u,opens u⟩
  | inf _ _ ha hb =>
    obtain ⟨_,c,ca⟩ := ha
    obtain ⟨_,d,cb⟩ := hb
    exact ⟨_,c.inf_sup d,ca.sup cb⟩
  | sup _ _ ha hb =>
    obtain ⟨_,c,ca⟩ := ha
    obtain ⟨_,d,cb⟩ := hb
    exact ⟨_,c.sup_inf d,ca.inf cb⟩

theorem principal (x y : X) : Constructible (principalCongr x y) := by
  rw [principalCongr_eq_of_inf_sup,principalCongr_eq_closedSub_sup_openSub inf_le_sup]
  exact (closed _).sup (opens _)

/-- Boolean supersets form a filtered family with meet Z. -/
def above (Z : SigmaSublocale X) := {C | Constructible C ∧ Z ≤ C}

theorem directed (Z : SigmaSublocale X) : DirectedOn (· ≥ ·) (above Z) :=
  fun A ha B hb => ⟨A ⊓ B,⟨ha.1.inf hb.1,le_inf ha.2 hb.2⟩,inf_le_left,inf_le_right⟩

theorem nonempty (Z : SigmaSublocale X) : (above Z).Nonempty := ⟨⊤,top,le_top⟩

theorem meet (Z : SigmaSublocale X) : InfSet.sInf (above Z) = Z :=
  le_antisymm (fun a b h => le_principalCongr_iff.mp
    (_root_.sInf_le (show principalCongr a b ∈ above Z from
      ⟨principal _ _,le_principalCongr_iff.mpr h⟩)))
    (_root_.le_sInf fun _ mem => mem.2)

end Constructible
end SigmaSublocale

namespace SigmaValuation
open SigmaSublocale
open scoped ENNReal
variable {X : Type*} [SigmaFrame X] {ν ρ : SigmaValuation (SigmaSublocale X)}
    [ν.IsFiniteValuation]

/-- Finite additivity already determines the price of every Boolean test. -/
theorem agree_constructible (eq : ν.onOpens = ρ.onOpens)
    {C : SigmaSublocale X} (h : Constructible C) : ν C = ρ C := by
  have step : ∀ W, (∀ x, ν (W ⊓ openSub x) = ρ (W ⊓ openSub x)) →
      ∀ x, ν (W ⊓ C ⊓ openSub x) = ρ (W ⊓ C ⊓ openSub x) := by
    induction h with
    | opens u =>
      intro W e x
      rw [inf_assoc,← openSub_inf,e]
    | closed u =>
      intro W e x
      let A := W ⊓ openSub x
      have cut (γ : SigmaValuation (SigmaSublocale X)) :
          γ (A ⊓ openSub u) + γ (A ⊓ closedSub u) = γ A := by
        rw [← γ.map_sup_of_Disjoint
            ((openSub_isCompl_closedSub u).disjoint.mono inf_le_right inf_le_right),
          ← inf_sup_left,openSub_sup_closedSub,inf_top_eq]
      have sub : ν (A ⊓ openSub u) = ρ (A ⊓ openSub u) := by
        unfold A
        rw [inf_assoc,← openSub_inf,e]
      rw [inf_right_comm]
      apply (ENNReal.add_right_inj (ν.measure_ne_top (A ⊓ openSub u))).mp
      exact (cut ν).trans ((e x).trans (by rw [sub]; exact (cut ρ).symm))
    | inf _ _ ha hb =>
      intro W e x
      rw [← inf_assoc W]
      exact hb _ (ha W e) x
    | @sup A B _ _ ha hb =>
      intro W e x
      rw [inf_sup_left,inf_sup_right]
      have i : (W ⊓ A ⊓ openSub x) ⊓ (W ⊓ B ⊓ openSub x) = W ⊓ A ⊓ B ⊓ openSub x := by
        rw [inf_inf_inf_comm,inf_idem,inf_inf_inf_comm,inf_idem,← inf_assoc W A B]
      apply (ENNReal.add_left_inj (ν.measure_ne_top (W ⊓ A ⊓ B ⊓ openSub x))).mp
      rw [← i,ν.map_sup_add_map_inf,i,hb _ (ha W e),← i,ρ.map_sup_add_map_inf,ha W e,hb W e]
  have op (x : X) : ν (openSub x) = ρ (openSub x) := congrArg (fun μ : SigmaValuation X => μ x) eq
  have k := step ⊤ (by intro x; rw [top_inf_eq,op]) ⊤
  simpa only [top_inf_eq,openSub_top,inf_top_eq] using k

omit [ν.IsFiniteValuation] in
theorem IsCocontinuous.boolean_price (h : ν.IsCocontinuous) (Z : SigmaSublocale X) :
    ν Z = ⨅ C ∈ Constructible.above Z, ν C := by
  have k := h _ (Constructible.directed Z) (Constructible.nonempty Z)
  rwa [IsCocontinuousOn,Constructible.meet] at k

theorem IsCocontinuous.open_ext (h : ν.IsCocontinuous)
    (k : ρ.IsCocontinuous) (eq : ν.onOpens = ρ.onOpens) : ν = ρ := by
  ext Z
  rw [h.boolean_price,k.boolean_price]
  exact iInf_congr fun _ => iInf_congr fun mem => agree_constructible eq mem.1

/-- Approximate complements characterize recovery by open neighborhoods
whenever a finite cocontinuous extension exists. -/
theorem IsCocontinuous.ordinary_iff (h : ν.IsCocontinuous) :
    (∀ Z, ν.onOpens.outerSub Z = ν Z) ↔ ν.onOpens.ApproximateComplements := by
  constructor
  · exact fun e => ν.onOpens.approximate_iff_valuation.mpr ⟨ν,fun Z => (e Z).symm⟩
  intro a Z
  have fin : a.extension.IsFiniteValuation :=
    ⟨by rw [a.extension_apply,outerSub_top,onOpens_top]; exact ν.measure_ne_top _⟩
  have coc : a.extension.IsCocontinuous := by
    rintro S d ⟨x,m⟩
    exact a.cocontinuous S d ⟨_,m⟩ ⟨_,m,a.extension.measure_lt_top _⟩
  have e : a.extension.onOpens = ν.onOpens :=
    SigmaValuation.ext fun x => ν.onOpens.outerSub_openSub x
  exact congrArg (fun μ : SigmaValuation (SigmaSublocale X) => μ Z) (coc.open_ext h e)

end SigmaValuation
