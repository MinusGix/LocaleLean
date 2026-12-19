/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.IntrinsicNull
import LocaleLean.Congruence.Dense

/-! # Common parts of random sublocales

Full support implies density. Inside a random sublocale nullity can be
recognized without using the reference valuation. In particular, two
laws agree about which parts of their intersection have zero mass.
-/

open scoped LocaleIntegral
namespace Random
open SigmaValuation SigmaSublocale
universe u
variable {X : Type u} [SigmaFrame X] (μ : SigmaValuation X) [IsFiniteValuation μ]
  (fit : IsFitted X)

include fit in
theorem ran_dense (supp : ∀ U, μ U = 0 → U = ⊥) : IsDense (ran μ) := by
  intro U e
  apply supp
  simpa using ((ran_rel_iff μ fit ⊥ U).mp e).2

local instance {Y : Type u} [SigmaFrame Y] (ν : SigmaValuation Y)
    [IsFiniteValuation ν] (b : X →σ Y) : IsFiniteValuation (ν.map b) :=
  ⟨by rw [map_apply, SigmaFrameHom.map_top]; exact ν.measure_ne_top _⟩

include fit in
/-- Any finite law carried by Z has its random sublocale inside Z. -/
theorem ran_map_le (Z : SigmaSublocale X) (ν : SigmaValuation Z.Quotient)
    [IsFiniteValuation ν] :
    ran (ν.map (SigmaSublocale.Quotient.mkHom Z)) ≤ Z := by
  rw [isFitted_le_iff fit]
  intro U h
  let ρ := ν.map (SigmaSublocale.Quotient.mkHom Z)
  rw [ran_le_openSub_iff _ fit]
  apply le_antisymm (ρ.le_map_top U)
  calc
    ρ ⊤ = ν ⊤ := by rw [show ρ = ν.map (SigmaSublocale.Quotient.mkHom Z) from rfl, map_apply,
      SigmaFrameHom.map_top]
    _ = ρ.outerSub Z := (map_mk_outer Z ν).symm
    _ ≤ ρ U := ρ.outerSub_le_of_le h

include fit in
theorem null_inside_ran_iff_no_probability (Z : SigmaSublocale X) (h : Z ≤ ran μ) :
    μ.outerSub Z = 0 ↔ ¬ ∃ ν : SigmaValuation Z.Quotient, IsProbabilityValuation ν := by
  constructor
  · rintro hz ⟨ν, hν⟩
    have m := (ran_le_iff_null μ fit _).mp ((ran_map_le fit Z ν).trans h) Z hz
    rw [map_mk_outer, hν.measure_top] at m
    exact one_ne_zero m
  · intro bad
    by_contra ne
    exact bad ⟨_, conditional_probability μ fit Z ne⟩

include fit in
theorem common_null_iff (ν : SigmaValuation X) [IsFiniteValuation ν]
    (Z : SigmaSublocale X) (h : Z ≤ ran μ ⊓ ran ν) :
    μ.outerSub Z = 0 ↔ ν.outerSub Z = 0 := by
  rw [null_inside_ran_iff_no_probability μ fit Z (h.trans inf_le_left),
    null_inside_ran_iff_no_probability ν fit Z (h.trans inf_le_right)]

end Random
