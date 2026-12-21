/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.UltrafilterTypes

/-! # The same outer prices on all complemented regions

All free ultrafilters give the same probability data if one keeps
only ordinary outer prices of complemented regions. The identification
even preserves faithfulness and which laws extend to regions.
-/

open TopologicalSpace SigmaValuation SigmaValuation.FiniteLaw SigmaCompleteLattice
open LocaleLean.Integration Order SpatialRegions SpatialRegions.FilterOpens
open scoped ENNReal
noncomputable section
namespace FreeUltrafilterLogic
open ProbabilityLaw
variable (u v : Free)

def relabel : Band (Logic v) ≃o Band (Logic u) := (bands v).trans (bands u).symm

def laws : ProbabilityLaw (Logic u) ≃ ProbabilityLaw (Logic v) := bandAction (relabel u v)

def tests : Part v ≃o Part u := (parts v).trans (parts u).symm

theorem scores (p : ProbabilityLaw (Logic u)) (S : Set (Option ℕ)) :
    (laws u v p).onBands ((bands v).symm S) = p.onBands ((bands u).symm S) := by
  rw [laws,bandAction_price,relabel,OrderIso.trans_apply,OrderIso.apply_symm_apply]

theorem mixes (p q : ProbabilityLaw (Logic u)) :
    laws u v (mix p q) = mix (laws u v p) (laws u v q) := bandAction_mix _ _ _

theorem strict_laws (p : ProbabilityLaw (Logic u)) :
    Random.IsFaithful (laws u v p).val ↔ Random.IsFaithful p.val := by
  rw [is_strict,is_strict]
  simp only [scores]

theorem extendible_laws (p : ProbabilityLaw (Logic u)) :
    (∃ ρ : SigmaValuation (Region v), ρ.onOpens = (laws u v p).val) ↔
      ∃ ρ : SigmaValuation (Region u), ρ.onOpens = p.val := by
  rw [extends_iff_extra,extends_iff_extra,scores]

theorem outer_prices (p : ProbabilityLaw (Logic u)) (c : Part v) :
    (laws u v p).val.outerSub c.elt = p.val.outerSub (tests u v c).elt := by
  rw [ordinary,ordinary,scores,tests,OrderIso.trans_apply,OrderIso.apply_symm_apply]

theorem hull_bound (A : Region u) : SigmaSublocale.fittedHull A ≤ A ⊔ extra u := by
  let : TopologicalSpace ℕ := space u
  let := t1 u
  refine (order (spec u)).mpr ⟨?_,fun _ => le_sup_right⟩
  rw [footprint_hull]
  intro x k
  exact (show atom x ≤ A from k).trans le_sup_left

theorem extra_formula (p : ProbabilityLaw (Logic u)) :
    p.val.outerSub (extra u) = p.finite.price (extra u) := by
  have h := hull_bound u (extra u)
  rw [sup_idem] at h
  change p.finite.val.outerSub (extra u) = _
  rw [p.finite.outer_hull,le_antisymm h (SigmaSublocale.le_fittedHull _)]

theorem extendible_prices (p : ProbabilityLaw (Logic u))
    (k : ∃ ρ : SigmaValuation (Region u), ρ.onOpens = p.val) (A : Region u) :
    p.finite.price A = p.val.outerSub A := by
  obtain ⟨ρ,r⟩ := k
  change ρ.onOpens = p.finite.val at r
  have t := complemented_ccc (strict u).choose_spec
  have z : ρ (extra u) = 0 := by
    rw [forced t r]
    let : TopologicalSpace ℕ := space u
    let := t1 u
    exact extension_common t r (limit_rare (spec u))
  refine le_antisymm (p.finite.price_le_outer _) ?_
  change p.finite.val.outerSub A ≤ _
  rw [p.finite.outer_hull,← forced t r,← forced t r]
  exact (ρ.mono (hull_bound u A)).trans ((ρ.map_sup _ _).trans (by rw [z,add_zero]))

theorem boolean_prices (p : ProbabilityLaw (Logic u))
    (k : ∃ ρ : SigmaValuation (Region u), ρ.onOpens = p.val) (c : Part v) :
    (laws u v p).finite.price c.elt = p.finite.price (tests u v c).elt := by
  rw [extendible_prices v _ ((extendible_laws u v p).mpr k),extendible_prices u p k,outer_prices]

theorem strict_zeros (p : ProbabilityLaw (Logic u)) (f : Random.IsFaithful p.val)
    (A : Region u) :
    p.val.outerSub A = 0 ↔ A = ⊥ ∨
      A = extra u ∧ ∃ ρ : SigmaValuation (Region u), ρ.onOpens = p.val := by
  have j : (∃ ρ : SigmaValuation (Region u), ρ.onOpens = p.val) ↔
      p.val.outerSub (extra u) = 0 := by
    rw [extends_iff_extra,← extra_event u,OrderIso.symm_apply_apply,
      onBands_apply,Band.region_price,extra_formula]
  rw [j]
  constructor
  · intro z
    have r := zero_rare (bot_unique ((p.finite.price_le_outer A).trans_eq z))
    rw [p.finite.carrier_top.mpr f] at r
    let : TopologicalSpace ℕ := space u
    let := t1 u
    have l := (rare_iff (spec u)).mp r
    rcases (limit_atom (spec u)).le_iff.mp l with b|b
    · exact Or.inl b
    change A = extra u at b
    exact Or.inr ⟨b,b ▸ z⟩
  rintro (rfl | ⟨rfl,k⟩)
  · exact p.val.outerSub_bot
  exact k

end FreeUltrafilterLogic
end
