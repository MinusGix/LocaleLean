/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.Measure.MeasureCongr

/-!
# Random σ-sublocales (MRS Section 6)

For a finite measure `μ` on a fitted σ-locale `X` with `μ(X) = M`, the set
`{Y ∈ S(X) | μ*(Y) = M}` is a filter on `S(X)`. Its meet `Ran(μ)` is the
smallest σ-sublocale of measure `M` — the *random σ-sublocale*.

## References

* [A. Simpson, *Measure, Randomness, and Sublocales*][simpson2011], Section 6
-/

universe u

open SigmaCompleteLattice SigmaCongr OpenFilter ENNReal SigmaValuation

namespace Random

variable {α : Type u} [SigmaFrame α] (μ : SigmaValuation α)

/-! ### The full-measure set -/

/-- The set of full-measure sublocales: `{Y | μ*(Y) = μ(⊤)}`. -/
def fullMeasureSet : Set (SigmaCongr α) :=
  { Y | outerSub μ Y = μ ⊤ }

variable [IsFiniteValuation μ]

theorem top_mem_fullMeasureSet : (⊤ : SigmaCongr α) ∈ fullMeasureSet μ :=
  outerSub_top μ

theorem fullMeasureSet_upward {Y Z : SigmaCongr α}
    (hY : Y ∈ fullMeasureSet μ) (hle : Y ≤ Z) : Z ∈ fullMeasureSet μ :=
  le_antisymm ((outerSub_top μ) ▸ outerSub_mono μ le_top)
    (hY ▸ outerSub_mono μ hle)

theorem fullMeasureSet_inf (hfit : SigmaCongr.IsFitted α) {Y Z : SigmaCongr α}
    (hY : Y ∈ fullMeasureSet μ) (hZ : Z ∈ fullMeasureSet μ) :
    Y ⊓ Z ∈ fullMeasureSet μ := by
  have hmod := outerSub_modular μ hfit Y Z
  rw [hY, hZ] at hmod
  have hle_sup : outerSub μ (Y ⊔ Z) ≤ μ ⊤ := (outerSub_top μ) ▸ outerSub_mono μ le_top
  have hle_inf : outerSub μ (Y ⊓ Z) ≤ μ ⊤ := (outerSub_top μ) ▸ outerSub_mono μ le_top
  show outerSub μ (Y ⊓ Z) = μ ⊤
  by_contra h
  have hlt : outerSub μ (Y ⊓ Z) < μ ⊤ := lt_of_le_of_ne hle_inf h
  have hne : outerSub μ (Y ⊔ Z) ≠ ⊤ :=
    ne_top_of_le_ne_top IsFiniteValuation.measure_top_lt_top hle_sup
  exact lt_irrefl (μ ⊤ + μ ⊤) (calc
    μ ⊤ + μ ⊤ = outerSub μ (Y ⊔ Z) + outerSub μ (Y ⊓ Z) := hmod
    _ < μ ⊤ + μ ⊤ := ENNReal.add_lt_add_of_le_of_lt hne hle_sup hlt)

theorem fullMeasureSet_directed (hfit : SigmaCongr.IsFitted α) :
    DirectedOn (· ≥ ·) (fullMeasureSet μ) :=
  fun Y hY Z hZ => ⟨Y ⊓ Z, fullMeasureSet_inf μ hfit hY hZ, inf_le_left, inf_le_right⟩

theorem fullMeasureSet_nonempty : (fullMeasureSet μ).Nonempty :=
  ⟨⊤, top_mem_fullMeasureSet μ⟩

/-! ### Definition of Ran(μ) -/

/-- `Ran(μ) = sInf {Y | μ*(Y) = μ(⊤)}`: the smallest full-measure sublocale. -/
noncomputable def ran : SigmaCongr α := InfSet.sInf (fullMeasureSet μ)

/-! ### Theorem 2.1: μ*(Ran(μ)) = M -/

theorem ran_measure (hfit : SigmaCongr.IsFitted α) : outerSub μ (ran μ) = μ ⊤ := by
  have hcocon := outerSubValuation_isCocontinuousOnFinite μ hfit
    (fullMeasureSet μ)
    (fullMeasureSet_directed μ hfit)
    (fullMeasureSet_nonempty μ)
    ⟨⊤, top_mem_fullMeasureSet μ, by show outerSub μ ⊤ < ⊤; rw [outerSub_top]; exact measure_lt_top μ ⊤⟩
  -- hcocon unfolds to: outerSub(sInf C) = ⨅ Y ∈ C, outerSub Y
  change outerSub μ (InfSet.sInf (fullMeasureSet μ)) = μ ⊤
  change outerSub μ (InfSet.sInf (fullMeasureSet μ)) =
    ⨅ Y ∈ fullMeasureSet μ, outerSub μ Y at hcocon
  rw [hcocon]
  -- ⨅ Y ∈ {Y | outerSub Y = M}, outerSub Y = M
  apply le_antisymm
  · calc ⨅ Y ∈ fullMeasureSet μ, outerSub μ Y
        ≤ outerSub μ ⊤ := iInf₂_le ⊤ (top_mem_fullMeasureSet μ)
      _ = μ ⊤ := outerSub_top μ
  · apply _root_.le_iInf; intro Y; apply _root_.le_iInf
    intro (hY : outerSub μ Y = μ ⊤); exact hY.symm.le

/-! ### Corollary 2: Ran(μ) ≤ openSub W ↔ μ(W) = M -/

theorem ran_le_openSub_iff (hfit : SigmaCongr.IsFitted α) (W : α) :
    ran μ ≤ openSub W ↔ μ W = μ ⊤ := by
  constructor
  · intro h
    apply le_antisymm (μ.le_map_top W)
    calc μ ⊤ = outerSub μ (ran μ) := (ran_measure μ hfit).symm
      _ ≤ outerSub μ (openSub W) := outerSub_mono μ h
      _ = μ W := outerSub_openSub μ W
  · intro h
    exact SigmaCongr.sInf_le (show openSub W ∈ fullMeasureSet μ by
      show outerSub μ (openSub W) = μ ⊤; rw [outerSub_openSub]; exact h)

/-! ### Ran(μ) = sInf {openSub W | μ(W) = M} -/

theorem ran_eq_sInf_openSub (hfit : SigmaCongr.IsFitted α) :
    ran μ = InfSet.sInf { Y | ∃ W, μ W = μ ⊤ ∧ openSub W = Y } := by
  apply le_antisymm
  · apply SigmaCongr.le_sInf; intro Y hY
    obtain ⟨W, hW, rfl⟩ := hY
    exact (ran_le_openSub_iff μ hfit W).mpr hW
  · apply SigmaCongr.le_sInf; intro Y hY
    apply hfit Y; intro W hYW
    have : μ W = μ ⊤ := le_antisymm (μ.le_map_top W)
      (calc μ ⊤ = outerSub μ Y := hY.symm
        _ ≤ outerSub μ (openSub W) := outerSub_mono μ hYW
        _ = μ W := outerSub_openSub μ W)
    exact SigmaCongr.sInf_le ⟨W, this, rfl⟩

/-! ### The full-measure filter F_M -/

/-- The filter `F_M = {W ∈ O(X) | μ(W) = μ(⊤)}` of full-measure opens. -/
def fullMeasureFilter : OpenFilter α where
  mem W := μ W = μ ⊤
  top_mem' := rfl
  upward' {U V} hU hle := le_antisymm (μ.le_map_top V)
    (hU ▸ μ.mono hle)
  inf_mem' {U V} hU hV := by
    apply le_antisymm (μ.le_map_top _)
    have hmod := μ.modular U V
    rw [hU, hV] at hmod
    -- hmod : μ ⊤ + μ ⊤ = μ (U ⊔ V) + μ (U ⊓ V)
    -- μ(U ⊔ V) ≤ μ ⊤, so μ(U ⊓ V) ≥ μ ⊤
    by_contra h; push_neg at h
    have hlt : μ (U ⊓ V) < μ ⊤ := h
    have hle_sup : μ (U ⊔ V) ≤ μ ⊤ := μ.le_map_top _
    have hne : μ (U ⊔ V) ≠ ⊤ :=
      ne_top_of_le_ne_top IsFiniteValuation.measure_top_lt_top hle_sup
    exact lt_irrefl (μ ⊤ + μ ⊤) (calc
      μ ⊤ + μ ⊤ = μ (U ⊔ V) + μ (U ⊓ V) := hmod
      _ < μ ⊤ + μ ⊤ := ENNReal.add_lt_add_of_le_of_lt hne hle_sup hlt)

/-- `outerFilter μ F_M = μ(⊤)`: the outer measure of the full-measure filter is M. -/
theorem outerFilter_fullMeasureFilter :
    outerFilter μ (fullMeasureFilter μ) = μ ⊤ := by
  apply le_antisymm
  · exact outerFilter_le_of_mem (show (fullMeasureFilter μ).mem ⊤ from rfl)
  · apply _root_.le_iInf; intro W; apply _root_.le_iInf
    intro (hW : μ W = μ ⊤); exact hW.symm.le

theorem fullMeasureFilter_lt_top :
    outerFilter μ (fullMeasureFilter μ) < ⊤ := by
  rw [outerFilter_fullMeasureFilter]; exact measure_lt_top μ ⊤

/-- `Ran(μ) = r(F_M)`: the random sublocale equals the measure-induced congruence
of the full-measure filter. -/
theorem ran_eq_measureCongr (hfit : SigmaCongr.IsFitted α) :
    ran μ = measureCongr μ (fullMeasureFilter μ) (fullMeasureFilter_lt_top μ) := by
  apply le_antisymm
  · exact SigmaCongr.sInf_le (show outerSub μ (measureCongr μ _ _) = μ ⊤ by
      rw [outerSub_measureCongr, outerFilter_fullMeasureFilter])
  · calc measureCongr μ _ _
        ≤ filterMeet (fullMeasureFilter μ) := measureCongr_le_filterMeet μ _
      _ = ran μ := by
          rw [ran_eq_sInf_openSub μ hfit]
          apply le_antisymm
          · apply SigmaCongr.le_sInf; intro Y hY
            obtain ⟨W, hW, rfl⟩ := hY
            exact filterMeet_le_openSub hW
          · apply le_filterMeet; intro W hW
            exact SigmaCongr.sInf_le ⟨W, hW, rfl⟩

/-! ### Prop 6.1: congruence characterization -/

/-- **Prop 6.1**: `U =_{Ran(μ)} V ↔ μ(U) = μ(U ⊓ V) ∧ μ(V) = μ(U ⊓ V)`.

Proof: Ran(μ) = r(F_M) where F_M = {W | μ(W) = M}. By Lemma 5.4, for any W ∈ F_M
with μ(W) = M < ∞: μ(W ⊓ U) - μ(W ⊓ U ⊓ V) ≤ μ(W) - μ°(F_M) = M - M = 0.
Taking W = ⊤: μ(U) - μ(U ⊓ V) = 0, so μ(U) = μ(U ⊓ V). Similarly μ(V) = μ(U ⊓ V). -/
theorem ran_rel_iff (hfit : SigmaCongr.IsFitted α) (U V : α) :
    (ran μ).rel U V ↔ (μ U = μ (U ⊓ V) ∧ μ V = μ (U ⊓ V)) := by
  rw [ran_eq_measureCongr μ hfit]
  constructor
  · intro hrel
    have hW : (fullMeasureFilter μ).mem ⊤ := rfl
    obtain ⟨h₁, h₂⟩ := uniform_of_measureCongrRel hrel hW (measure_lt_top μ ⊤)
    rw [outerFilter_fullMeasureFilter, tsub_self] at h₁ h₂
    simp only [top_inf_eq] at h₁ h₂
    -- h₁ : μ U - μ (U ⊓ V) ≤ 0, so μ U ≤ μ (U ⊓ V)
    constructor
    · exact le_antisymm (tsub_eq_zero_iff_le.mp (le_zero_iff.mp h₁)) (μ.mono inf_le_left)
    · have h₂' : μ V - μ (V ⊓ U) ≤ 0 := by rwa [show V ⊓ U = U ⊓ V from by grind]
      rw [show U ⊓ V = V ⊓ U from by grind]
      exact le_antisymm (tsub_eq_zero_iff_le.mp (le_zero_iff.mp h₂')) (μ.mono inf_le_left)
  · intro ⟨hU, hV⟩
    apply measureCongrRel_of_uniform (fullMeasureFilter_lt_top μ)
    intro W hW hWfin
    rw [outerFilter_fullMeasureFilter, show μ W = μ ⊤ from hW, tsub_self]
    -- Both components: μ(W ⊓ ?) - μ(W ⊓ ? ⊓ ?) ≤ μ(?) - μ(? ⊓ ?) = 0
    have hfin_uv : μ (U ⊓ V) < ⊤ := measure_lt_top μ _
    refine ⟨?_, ?_⟩
    · -- Lemma 2.5: μ(W ⊓ U) - μ(W ⊓ U ⊓ V) ≤ μ(U) - μ(U ⊓ V) = 0
      have h := μ.modular_sub (x := W) (y := U) (y' := U ⊓ V) inf_le_left hfin_uv
      rw [show W ⊓ (U ⊓ V) = W ⊓ U ⊓ V from by grind] at h
      rw [hU, tsub_self] at h; exact h
    · -- Lemma 2.5: μ(W ⊓ V) - μ(W ⊓ V ⊓ U) ≤ μ(V) - μ(V ⊓ U) = 0
      have h := μ.modular_sub (x := W) (y := V) (y' := V ⊓ U) inf_le_left
        (by rw [show V ⊓ U = U ⊓ V from by grind]; exact hfin_uv)
      rw [show W ⊓ (V ⊓ U) = W ⊓ U ⊓ V from by grind,
          show V ⊓ U = U ⊓ V from by grind] at h
      rw [hV, tsub_self] at h; exact h

/-! ### Prop 6.3 + Def 6.4 -/

/-- A measure is *faithful* if `U ≤ V → μ(U) = μ(V) → U = V`. -/
def IsFaithful : Prop := ∀ U V : α, U ≤ V → μ U = μ V → U = V

/-- **Prop 6.3**: `Ran(μ) = ⊤ ↔ μ is faithful`. -/
theorem ran_eq_top_iff (hfit : SigmaCongr.IsFitted α) :
    ran μ = ⊤ ↔ IsFaithful μ := by
  constructor
  · -- →: Ran(μ) = ⊤ → faithful
    intro hran U V hle hμ
    -- U ≤ V and μ(U) = μ(V). Then μ(U) = μ(U ⊓ V) = μ(V) since U ⊓ V = U.
    have : (ran μ).rel U V := by
      rw [ran_rel_iff μ hfit]
      rw [inf_eq_left.mpr hle]; exact ⟨rfl, hμ.symm⟩
    -- Ran(μ) = ⊤ means (⊤ : SigmaCongr).rel U V, i.e., U = V
    rwa [hran] at this
  · -- ←: faithful → Ran(μ) = ⊤
    intro hfaith
    -- Need: ⊤ ≤ Ran(μ), i.e., (ran μ).rel U V → (⊤ : SigmaCongr).rel U V (= U = V)
    -- By Prop 6.1: (ran μ).rel U V → μ(U) = μ(U ⊓ V) = μ(V)
    -- Since U ⊓ V ≤ U and μ(U ⊓ V) = μ(U): faithfulness gives U ⊓ V = U, so U ≤ V.
    -- Similarly V ≤ U. So U = V.
    apply le_antisymm le_top
    intro U V hrel
    rw [ran_rel_iff μ hfit] at hrel
    -- hrel.1 : μ U = μ (U ⊓ V), hrel.2 : μ V = μ (U ⊓ V)
    have hUV : U ⊓ V = U := hfaith _ _ inf_le_left hrel.1.symm
    have hVU : V ⊓ U = V := hfaith _ _ inf_le_left
      (show μ (V ⊓ U) = μ V by rw [show V ⊓ U = U ⊓ V from by grind]; exact hrel.2.symm)
    exact le_antisymm (hUV ▸ inf_le_right) (hVU ▸ inf_le_right)

/-- X is *random* (Def 6.4) if `Ran(μ) = ⊤`. -/
def IsRandom : Prop := ran μ = ⊤

/-! ### Prop 6.2: null symmetric difference characterization -/

/-- Complementarity: `openSub W ⊔ closedSub W = ⊤`. -/
private theorem openSub_sup_closedSub_eq (W : α) :
    openSub W ⊔ closedSub W = ⊤ :=
  le_antisymm le_top (SigmaCongr.top_le_openSub_sup_closedSub W)

/-- Complementarity: `openSub W ⊓ closedSub W = ⊥`. -/
private theorem openSub_inf_closedSub_eq (W : α) :
    openSub W ⊓ closedSub W = ⊥ :=
  le_antisymm
    (fun a b _ => SigmaCongr.openSub_inf_closedSub W _ inf_le_left inf_le_right a b)
    bot_le

/-- When `W' ≤ W`, `openSub W ⊔ closedSub W' = ⊤` (closed gets bigger). -/
private theorem openSub_sup_closedSub_of_le {W W' : α} (h : W' ≤ W) :
    openSub W ⊔ closedSub W' = ⊤ :=
  le_antisymm le_top
    (le_trans (SigmaCongr.top_le_openSub_sup_closedSub W)
      (sup_le_sup_left (SigmaCongr.closedSub_anti h) _))

/-- The "symmetric difference sublocale" `openSub (U ⊔ V) ⊓ closedSub (U ⊓ V)` has
outer measure `μ(U ⊔ V) - μ(U ⊓ V)`.

Key step: from complementarity modularity applied to both `(U ⊔ V, U ⊓ V)` and `(U ⊓ V, U ⊓ V)`,
we get `μ(U ⊔ V) = μ(U ⊓ V) + outerSub μ (symm_diff)`. -/
theorem outerSub_openSub_inf_closedSub (hfit : SigmaCongr.IsFitted α) (U V : α) :
    μ (U ⊔ V) = μ (U ⊓ V) +
      outerSub μ (openSub (U ⊔ V) ⊓ closedSub (U ⊓ V)) := by
  -- eq1: from modularity of μ* on (openSub(U⊔V), closedSub(U⊓V))
  have eq1 := outerSub_modular μ hfit (openSub (U ⊔ V)) (closedSub (U ⊓ V))
  rw [openSub_sup_closedSub_of_le (inf_le_sup : U ⊓ V ≤ U ⊔ V),
      outerSub_top, outerSub_openSub] at eq1
  -- eq1 : μ(U⊔V) + outerSub(closedSub(U⊓V)) = μ(⊤) + outerSub(symm_diff)
  -- eq2: from modularity of μ* on (openSub(U⊓V), closedSub(U⊓V))
  have eq2 := outerSub_modular μ hfit (openSub (U ⊓ V)) (closedSub (U ⊓ V))
  rw [openSub_sup_closedSub_eq, openSub_inf_closedSub_eq,
      outerSub_top, outerSub_bot, outerSub_openSub] at eq2
  -- eq2 : μ(U⊓V) + outerSub(closedSub(U⊓V)) = μ(⊤) + 0
  rw [add_zero] at eq2
  -- eq2: μ(U⊓V) + c = μ(⊤), so c < ⊤
  have hc_ne : outerSub μ (closedSub (U ⊓ V)) ≠ ⊤ :=
    ne_top_of_le_ne_top (IsFiniteValuation.measure_top_lt_top (μ := μ))
      (eq2 ▸ le_add_left le_rfl)
  -- Substitute eq2 into eq1, rearrange, cancel c
  rw [← eq2, add_comm (μ (U ⊔ V)),
      add_comm (μ (U ⊓ V)) (outerSub μ (closedSub (U ⊓ V))), add_assoc] at eq1
  exact WithTop.add_left_cancel hc_ne eq1

/-- **Prop 6.2**: `U =_{Ran(μ)} V` iff the "symmetric difference" sublocale
`openSub (U ⊔ V) ⊓ closedSub (U ⊓ V)` has outer measure zero. -/
theorem ran_rel_iff_null_symm_diff (hfit : SigmaCongr.IsFitted α) (U V : α) :
    (ran μ).rel U V ↔
      outerSub μ (openSub (U ⊔ V) ⊓ closedSub (U ⊓ V)) = 0 := by
  rw [ran_rel_iff μ hfit]
  have key := outerSub_openSub_inf_closedSub μ hfit U V
  -- key : μ(U⊔V) = μ(U⊓V) + outerSub(symm_diff)
  have hne_inf := ne_top_of_lt (measure_lt_top μ (U ⊓ V))
  constructor
  · -- Forward: μ U = μ(U⊓V) ∧ μ V = μ(U⊓V) → outerSub = 0
    intro ⟨hU, hV⟩
    -- Modularity: μ(U⊓V) + μ(U⊓V) = μ(U⊔V) + μ(U⊓V), so μ(U⊔V) = μ(U⊓V)
    have hmod := μ.modular U V
    rw [hU, hV] at hmod
    have hsup_eq : μ (U ⊔ V) = μ (U ⊓ V) :=
      WithTop.add_right_cancel hne_inf hmod.symm
    -- key becomes μ(U⊓V) = μ(U⊓V) + outerSub, cancel to get outerSub = 0
    rw [hsup_eq] at key
    exact (WithTop.add_left_cancel hne_inf
      (show μ (U ⊓ V) + 0 = μ (U ⊓ V) +
        outerSub μ (openSub (U ⊔ V) ⊓ closedSub (U ⊓ V)) by
          rw [add_zero]; exact key)).symm
  · -- Backward: outerSub = 0 → μ U = μ(U⊓V) ∧ μ V = μ(U⊓V)
    intro hs
    rw [hs, add_zero] at key
    -- key : μ(U⊔V) = μ(U⊓V)
    -- Modularity: μ U + μ V = μ(U⊓V) + μ(U⊓V)
    have hmod := μ.modular U V
    rw [key] at hmod
    have hU_ge := μ.mono (inf_le_left : U ⊓ V ≤ U)
    have hV_ge := μ.mono (inf_le_right : U ⊓ V ≤ V)
    constructor
    · by_contra h
      have hlt := lt_of_le_of_ne hU_ge (Ne.symm h)
      exact lt_irrefl _ (calc
        μ (U ⊓ V) + μ (U ⊓ V) = μ U + μ V := hmod.symm
        _ > μ (U ⊓ V) + μ V :=
            ENNReal.add_lt_add_right
              (ne_top_of_lt (measure_lt_top μ _)) hlt
        _ ≥ μ (U ⊓ V) + μ (U ⊓ V) := by
            exact add_le_add (le_refl _) hV_ge)
    · by_contra h
      have hlt := lt_of_le_of_ne hV_ge (Ne.symm h)
      exact lt_irrefl _ (calc
        μ (U ⊓ V) + μ (U ⊓ V) = μ U + μ V := hmod.symm
        _ > μ U + μ (U ⊓ V) :=
            ENNReal.add_lt_add_left
              (ne_top_of_lt (measure_lt_top μ _)) hlt
        _ ≥ μ (U ⊓ V) + μ (U ⊓ V) := by
            exact add_le_add hU_ge (le_refl _))

end Random
