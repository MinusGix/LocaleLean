/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.Measure.OuterMeasure

/-!
# Measure-induced congruence (MRS Section 5, Proposition 5.5)

Given a finite-measure filter `F ∈ Fil(O(X))` and a σ-valuation `μ`, we define the
*measure-induced congruence* `r(F)` on `O(X)` by:

  `U =_{r(F)} V` iff ∀ ε > 0, ∃ W ∈ F with μ(W) < ∞ and
    μ(W ⊓ U) - μ(W ⊓ U ⊓ V) < ε  and  μ(W ⊓ V) - μ(W ⊓ U ⊓ V) < ε

Proposition 5.5 states:
1. `=_{r(F)}` is a σ-congruence on `O(X)`.
2. `r(F) ≤ filterMeet F` (the sublocale is contained in ⋂F).
3. `outerSub μ (r(F)) = outerFilter μ F` (the outer measure is preserved).

## References

* [A. Simpson, *Measure, Randomness, and Sublocales*][simpson2011], Section 5
-/

universe u

open SigmaCompleteLattice SigmaCongr OpenFilter ENNReal

namespace SigmaValuation

variable {α : Type u} [SigmaFrame α]

/-! ### The measure-induced relation -/

/-- The measure-induced relation `=_{r(F)}` (Definition after Example 5.3). -/
def measureCongrRel (μ : SigmaValuation α) (F : OpenFilter α) (U V : α) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ W, F.mem W ∧ μ W < ⊤ ∧
    μ (W ⊓ U) - μ (W ⊓ U ⊓ V) < ε ∧
    μ (W ⊓ V) - μ (W ⊓ U ⊓ V) < ε

/-! ### Helper: finite-measure witness extraction -/

/-- If `μ°(F) < ⊤`, there exists `W ∈ F` with `μ(W) < ⊤`. -/
theorem exists_finite_mem_of_outerFilter_lt_top {μ : SigmaValuation α}
    {F : OpenFilter α} (hfin : outerFilter μ F < ⊤) :
    ∃ W, F.mem W ∧ μ W < ⊤ := by
  by_contra h; push_neg at h
  have : outerFilter μ F = ⊤ := by
    rw [outerFilter]; apply le_antisymm le_top
    exact _root_.le_iInf fun U => _root_.le_iInf fun hU => h U hU
  exact absurd (this ▸ hfin) (lt_irrefl _)

/-! ### Basic properties -/

/-- Reflexivity of `=_{r(F)}`. -/
theorem measureCongrRel_refl {μ : SigmaValuation α} {F : OpenFilter α}
    (hfin : outerFilter μ F < ⊤) (U : α) : measureCongrRel μ F U U := by
  intro ε hε
  obtain ⟨W, hW, hWfin⟩ := exists_finite_mem_of_outerFilter_lt_top hfin
  refine ⟨W, hW, hWfin, ?_, ?_⟩ <;> {
    have : W ⊓ U ⊓ U = W ⊓ U := by grind
    rw [this, tsub_self]; exact hε
  }

/-- Symmetry of `=_{r(F)}`. -/
theorem measureCongrRel_symm {μ : SigmaValuation α} {F : OpenFilter α}
    {U V : α} (h : measureCongrRel μ F U V) :
    measureCongrRel μ F V U := by
  intro ε hε
  obtain ⟨W, hW, hfin, h₁, h₂⟩ := h ε hε
  have hc : W ⊓ U ⊓ V = W ⊓ V ⊓ U := by grind
  exact ⟨W, hW, hfin, by rwa [← hc], by rwa [← hc]⟩

/-! ### Lemma 5.4 -/

/-- `outerFilter μ F ≤ μ U` for any `U ∈ F`. -/
theorem outerFilter_le_of_mem {μ : SigmaValuation α} {F : OpenFilter α}
    {U : α} (hU : F.mem U) : outerFilter μ F ≤ μ U :=
  iInf₂_le U hU

/-- **Lemma 5.4** (→): If `U =_{r(F)} V` and `W ∈ F` has finite measure, then
`μ(W ⊓ U) - μ(W ⊓ U ⊓ V) ≤ μ(W) - μ°(F)`. Uses Lemmas 2.5-2.6.

Proof: For any ε > 0, the relation gives W' ∈ F with μ(W' ⊓ U) - μ(W' ⊓ U ⊓ V) < ε.
By Lemma 2.5: μ((W ⊓ W') ⊓ U) - μ((W ⊓ W') ⊓ U ⊓ V) ≤ μ(W' ⊓ U) - μ(W' ⊓ U ⊓ V).
By Lemma 2.6: μ(W ⊓ U) - μ(W ⊓ U ⊓ V) ≤ above + μ(W) - μ(W ⊓ W').
Since W ⊓ W' ∈ F: μ(W ⊓ W') ≥ μ°(F), so μ(W) - μ(W ⊓ W') ≤ μ(W) - μ°(F).
Combining: μ(W ⊓ U) - μ(W ⊓ U ⊓ V) < ε + μ(W) - μ°(F). Take ε → 0. -/
theorem uniform_of_measureCongrRel {μ : SigmaValuation α} {F : OpenFilter α}
    {U V : α} (hrel : measureCongrRel μ F U V)
    {W : α} (hW : F.mem W) (_hWfin : μ W < ⊤) :
    μ (W ⊓ U) - μ (W ⊓ U ⊓ V) ≤ μ W - outerFilter μ F ∧
    μ (W ⊓ V) - μ (W ⊓ U ⊓ V) ≤ μ W - outerFilter μ F := by
  -- Core argument for one component: given witnesses for μ(W' ⊓ A) - μ(W' ⊓ A ⊓ B) < ε,
  -- derive μ(W ⊓ A) - μ(W ⊓ A ⊓ B) ≤ μ(W) - μ°(F).
  have core : ∀ (A B : α),
      (∀ ε : ℝ≥0∞, 0 < ε → ∃ W', F.mem W' ∧ μ W' < ⊤ ∧
        μ (W' ⊓ A) - μ (W' ⊓ A ⊓ B) < ε) →
      μ (W ⊓ A) - μ (W ⊓ A ⊓ B) ≤ μ W - outerFilter μ F := by
    intro A B hAB
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    obtain ⟨W', hW', hW'fin, hW'bound⟩ := hAB ε (by exact_mod_cast hε)
    -- Lemma 2.5: μ(W ⊓ (W' ⊓ A)) - μ(W ⊓ (W' ⊓ A ⊓ B)) ≤ μ(W' ⊓ A) - μ(W' ⊓ A ⊓ B)
    have hle_AB : W' ⊓ A ⊓ B ≤ W' ⊓ A := inf_le_left
    have hfin_AB : μ (W' ⊓ A ⊓ B) < ⊤ :=
      lt_of_le_of_lt (μ.mono (le_trans hle_AB inf_le_left)) hW'fin
    have step1 : μ (W ⊓ (W' ⊓ A)) - μ (W ⊓ (W' ⊓ A ⊓ B)) ≤
        μ (W' ⊓ A) - μ (W' ⊓ A ⊓ B) :=
      μ.modular_sub hle_AB hfin_AB
    -- Lemma 2.6: μ(W ⊓ A) - μ(W ⊓ (A ⊓ B)) ≤ μ((W⊓W')⊓A) - μ((W⊓W')⊓(A⊓B)) + (μ W - μ(W⊓W'))
    have hWW'_le : W ⊓ W' ≤ W := inf_le_left
    have hWW'fin : μ (W ⊓ W') < ⊤ := lt_of_le_of_lt (μ.mono inf_le_right) hW'fin
    have step2 : μ (W ⊓ A) - μ (W ⊓ (A ⊓ B)) ≤
        μ ((W ⊓ W') ⊓ A) - μ ((W ⊓ W') ⊓ (A ⊓ B)) + (μ W - μ (W ⊓ W')) :=
      μ.modular_sub_double hWW'_le hWW'fin
    -- AC rewrites to connect step1 and step2
    rw [show W ⊓ (W' ⊓ A) = (W ⊓ W') ⊓ A from by grind,
        show W ⊓ (W' ⊓ A ⊓ B) = (W ⊓ W') ⊓ (A ⊓ B) from by grind] at step1
    rw [show W ⊓ A ⊓ B = W ⊓ (A ⊓ B) from by grind]
    -- outerFilter ≤ μ(W ⊓ W') since W ⊓ W' ∈ F
    have h_outer_le : outerFilter μ F ≤ μ (W ⊓ W') :=
      outerFilter_le_of_mem (F.inf_mem' hW hW')
    have h_gap_le : μ W - μ (W ⊓ W') ≤ μ W - outerFilter μ F :=
      tsub_le_tsub_left h_outer_le (μ W)
    calc μ (W ⊓ A) - μ (W ⊓ (A ⊓ B))
        ≤ μ ((W ⊓ W') ⊓ A) - μ ((W ⊓ W') ⊓ (A ⊓ B)) + (μ W - μ (W ⊓ W')) := step2
      _ ≤ (μ (W' ⊓ A) - μ (W' ⊓ A ⊓ B)) + (μ W - outerFilter μ F) := by
          gcongr
      _ ≤ ↑ε + (μ W - outerFilter μ F) := by gcongr
      _ = μ W - outerFilter μ F + ↑ε := add_comm _ _
  constructor
  · exact core U V (fun ε hε => by
      obtain ⟨W', hW', hfin', h₁, _⟩ := hrel ε hε
      exact ⟨W', hW', hfin', h₁⟩)
  · have := core V U (fun ε hε => by
      obtain ⟨W', hW', hfin', _, h₂⟩ := hrel ε hε
      exact ⟨W', hW', hfin', by rwa [show W' ⊓ V ⊓ U = W' ⊓ U ⊓ V from by grind]⟩)
    rwa [show W ⊓ V ⊓ U = W ⊓ U ⊓ V from by grind] at this

/-- **Lemma 5.4** (←): The uniform bound implies the relation. -/
theorem measureCongrRel_of_uniform {μ : SigmaValuation α} {F : OpenFilter α}
    (hfin : outerFilter μ F < ⊤) {U V : α}
    (h : ∀ W, F.mem W → μ W < ⊤ →
      μ (W ⊓ U) - μ (W ⊓ U ⊓ V) ≤ μ W - outerFilter μ F ∧
      μ (W ⊓ V) - μ (W ⊓ U ⊓ V) ≤ μ W - outerFilter μ F) :
    measureCongrRel μ F U V := by
  intro ε hε
  -- Find W ∈ F with μ(W) < outerFilter μ F + ε
  -- Since outerFilter = iInf, for any ε > 0, ∃ W ∈ F with μ(W) < outerFilter + ε
  have ⟨W, hW, hWlt⟩ : ∃ W, F.mem W ∧ μ W < outerFilter μ F + ε := by
    by_contra hall; push_neg at hall
    have : outerFilter μ F + ε ≤ outerFilter μ F :=
      _root_.le_iInf fun U => _root_.le_iInf fun hU => hall U hU
    exact absurd (ENNReal.lt_add_right hfin.ne hε.ne') (not_lt.mpr this)
  have hWfin : μ W < ⊤ := lt_of_lt_of_le hWlt le_top
  obtain ⟨h₁, h₂⟩ := h W hW hWfin
  have hgap : μ W - outerFilter μ F < ε :=
    ENNReal.sub_lt_of_lt_add (outerFilter_le_of_mem hW) (add_comm (outerFilter μ F) ε ▸ hWlt)
  exact ⟨W, hW, hWfin, lt_of_le_of_lt h₁ hgap, lt_of_le_of_lt h₂ hgap⟩

/-! ### Transitivity (Prop 5.5, uses Lemmas 2.5-2.6) -/

theorem measureCongrRel_trans {μ : SigmaValuation α} {F : OpenFilter α}
    (hfin : outerFilter μ F < ⊤) {U V W : α}
    (h₁ : measureCongrRel μ F U V) (h₂ : measureCongrRel μ F V W) :
    measureCongrRel μ F U W := by
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have ⟨Y, hY, hYlt⟩ : ∃ Y, F.mem Y ∧ μ Y < outerFilter μ F + ε / 2 := by
    by_contra hall; push_neg at hall
    have : outerFilter μ F + ε / 2 ≤ outerFilter μ F :=
      _root_.le_iInf fun U => _root_.le_iInf fun hU => hall U hU
    exact absurd (ENNReal.lt_add_right hfin.ne hε2.ne') (not_lt.mpr this)
  have hYfin : μ Y < ⊤ := lt_of_lt_of_le hYlt le_top
  have hgap : μ Y - outerFilter μ F < ε / 2 :=
    ENNReal.sub_lt_of_lt_add (outerFilter_le_of_mem hY)
      (add_comm (outerFilter μ F) (ε / 2) ▸ hYlt)
  obtain ⟨hUV, hVU⟩ := uniform_of_measureCongrRel h₁ hY hYfin
  obtain ⟨hVW, hWV⟩ := uniform_of_measureCongrRel h₂ hY hYfin
  have hUVlt : μ (Y ⊓ U) - μ (Y ⊓ U ⊓ V) < ε / 2 := lt_of_le_of_lt hUV hgap
  have hVUlt : μ (Y ⊓ V) - μ (Y ⊓ U ⊓ V) < ε / 2 := lt_of_le_of_lt hVU hgap
  have hVWlt : μ (Y ⊓ V) - μ (Y ⊓ V ⊓ W) < ε / 2 := lt_of_le_of_lt hVW hgap
  have hWVlt : μ (Y ⊓ W) - μ (Y ⊓ V ⊓ W) < ε / 2 := lt_of_le_of_lt hWV hgap
  have hYUVfin : μ (Y ⊓ U ⊓ V) < ⊤ :=
    lt_of_le_of_lt (μ.mono (le_trans inf_le_left inf_le_left)) hYfin
  have hYVWfin : μ (Y ⊓ V ⊓ W) < ⊤ :=
    lt_of_le_of_lt (μ.mono (le_trans inf_le_left inf_le_left)) hYfin
  have hYWVfin : μ (Y ⊓ W ⊓ V) < ⊤ :=
    lt_of_le_of_lt (μ.mono (le_trans inf_le_left inf_le_left)) hYfin
  have hYVUfin : μ (Y ⊓ V ⊓ U) < ⊤ :=
    lt_of_le_of_lt (μ.mono (le_trans inf_le_left inf_le_left)) hYfin
  refine ⟨Y, hY, hYfin, ?_, ?_⟩
  · have step1 :
        μ (Y ⊓ U) - μ (Y ⊓ U ⊓ W) ≤
          μ (Y ⊓ U ⊓ V) - μ (Y ⊓ U ⊓ V ⊓ W) +
            (μ (Y ⊓ U) - μ (Y ⊓ U ⊓ V)) := by
      simpa [inf_assoc, inf_left_comm, inf_comm] using
        (μ.modular_sub_double (x := Y ⊓ U) (x' := Y ⊓ U ⊓ V) (y := ⊤) (y' := W)
          (by exact inf_le_left) hYUVfin)
    have step2 :
        μ (Y ⊓ U ⊓ V) - μ (Y ⊓ U ⊓ V ⊓ W) ≤
          μ (Y ⊓ V) - μ (Y ⊓ V ⊓ W) := by
      simpa [inf_assoc, inf_left_comm, inf_comm] using
        (μ.modular_sub (x := Y ⊓ U) (y := Y ⊓ V) (y' := Y ⊓ V ⊓ W)
          (by exact inf_le_left) hYVWfin)
    calc
      μ (Y ⊓ U) - μ (Y ⊓ U ⊓ W)
          ≤ μ (Y ⊓ U ⊓ V) - μ (Y ⊓ U ⊓ V ⊓ W) +
              (μ (Y ⊓ U) - μ (Y ⊓ U ⊓ V)) := step1
      _ ≤ (μ (Y ⊓ V) - μ (Y ⊓ V ⊓ W)) + (μ (Y ⊓ U) - μ (Y ⊓ U ⊓ V)) := by
            gcongr
      _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hVWlt hUVlt
      _ = ε := ENNReal.add_halves ε
  · have step1 :
        μ (Y ⊓ W) - μ (Y ⊓ W ⊓ U) ≤
          μ (Y ⊓ W ⊓ V) - μ (Y ⊓ W ⊓ V ⊓ U) +
            (μ (Y ⊓ W) - μ (Y ⊓ W ⊓ V)) := by
      simpa [inf_assoc, inf_left_comm, inf_comm] using
        (μ.modular_sub_double (x := Y ⊓ W) (x' := Y ⊓ W ⊓ V) (y := ⊤) (y' := U)
          (by exact inf_le_left) hYWVfin)
    have step2 :
        μ (Y ⊓ W ⊓ V) - μ (Y ⊓ W ⊓ V ⊓ U) ≤
          μ (Y ⊓ V) - μ (Y ⊓ V ⊓ U) := by
      simpa [inf_assoc, inf_left_comm, inf_comm] using
        (μ.modular_sub (x := Y ⊓ W) (y := Y ⊓ V) (y' := Y ⊓ V ⊓ U)
          (by exact inf_le_left) hYVUfin)
    calc
      μ (Y ⊓ W) - μ (Y ⊓ U ⊓ W)
          = μ (Y ⊓ W) - μ (Y ⊓ W ⊓ U) := by
              simp [inf_left_comm, inf_comm]
      _ ≤ μ (Y ⊓ W ⊓ V) - μ (Y ⊓ W ⊓ V ⊓ U) +
            (μ (Y ⊓ W) - μ (Y ⊓ W ⊓ V)) := step1
      _ ≤ (μ (Y ⊓ V) - μ (Y ⊓ V ⊓ U)) + (μ (Y ⊓ W) - μ (Y ⊓ W ⊓ V)) := by
            gcongr
      _ < ε / 2 + ε / 2 := by
            refine ENNReal.add_lt_add ?_ ?_
            · simpa [inf_assoc, inf_left_comm, inf_comm] using hVUlt
            · simpa [inf_assoc, inf_left_comm, inf_comm] using hWVlt
      _ = ε := ENNReal.add_halves ε

/-! ### Congruence with ⊓ -/

theorem measureCongrRel_inf_congr {μ : SigmaValuation α} {F : OpenFilter α}
    (hfin : outerFilter μ F < ⊤) {a a' b b' : α}
    (ha : measureCongrRel μ F a a') (hb : measureCongrRel μ F b b') :
    measureCongrRel μ F (a ⊓ b) (a' ⊓ b') := by
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have ⟨Y, hY, hYlt⟩ : ∃ Y, F.mem Y ∧ μ Y < outerFilter μ F + ε / 2 := by
    by_contra hall; push_neg at hall
    have : outerFilter μ F + ε / 2 ≤ outerFilter μ F :=
      _root_.le_iInf fun U => _root_.le_iInf fun hU => hall U hU
    exact absurd (ENNReal.lt_add_right hfin.ne hε2.ne') (not_lt.mpr this)
  have hYfin : μ Y < ⊤ := lt_of_lt_of_le hYlt le_top
  have hgap : μ Y - outerFilter μ F < ε / 2 :=
    ENNReal.sub_lt_of_lt_add (outerFilter_le_of_mem hY)
      (add_comm (outerFilter μ F) (ε / 2) ▸ hYlt)
  obtain ⟨haa, haa'⟩ := uniform_of_measureCongrRel ha hY hYfin
  obtain ⟨hbb, hbb'⟩ := uniform_of_measureCongrRel hb hY hYfin
  have haalt : μ (Y ⊓ a) - μ (Y ⊓ a ⊓ a') < ε / 2 := lt_of_le_of_lt haa hgap
  have haa'lt : μ (Y ⊓ a') - μ (Y ⊓ a ⊓ a') < ε / 2 := lt_of_le_of_lt haa' hgap
  have hbblt : μ (Y ⊓ b) - μ (Y ⊓ b ⊓ b') < ε / 2 := lt_of_le_of_lt hbb hgap
  have hbb'lt : μ (Y ⊓ b') - μ (Y ⊓ b ⊓ b') < ε / 2 := lt_of_le_of_lt hbb' hgap
  have hYaa'fin : μ (Y ⊓ a ⊓ a') < ⊤ :=
    lt_of_le_of_lt (μ.mono (le_trans inf_le_left inf_le_left)) hYfin
  have hYbb'fin : μ (Y ⊓ b ⊓ b') < ⊤ :=
    lt_of_le_of_lt (μ.mono (le_trans inf_le_left inf_le_left)) hYfin
  have hYaa'bfin : μ (Y ⊓ a ⊓ a' ⊓ b) < ⊤ :=
    lt_of_le_of_lt (μ.mono (by
      simpa [inf_assoc] using
        (inf_le_left : (Y ⊓ a ⊓ a') ⊓ b ≤ Y ⊓ a ⊓ a'))) hYaa'fin
  have hYaa'b'fin : μ (Y ⊓ a ⊓ a' ⊓ b') < ⊤ :=
    lt_of_le_of_lt (μ.mono (by
      simpa [inf_assoc] using
        (inf_le_left : (Y ⊓ a ⊓ a') ⊓ b' ≤ Y ⊓ a ⊓ a'))) hYaa'fin
  refine ⟨Y, hY, hYfin, ?_, ?_⟩
  · have step1 :
        μ (Y ⊓ a ⊓ b) - μ (Y ⊓ a ⊓ b ⊓ a' ⊓ b') ≤
          μ (Y ⊓ a ⊓ a' ⊓ b) - μ (Y ⊓ a ⊓ a' ⊓ b ⊓ b') +
            (μ (Y ⊓ a ⊓ b) - μ (Y ⊓ a ⊓ a' ⊓ b)) := by
      simpa [inf_assoc, inf_left_comm, inf_comm] using
        (μ.modular_sub_double
          (x := Y ⊓ a ⊓ b) (x' := Y ⊓ a ⊓ a' ⊓ b) (y := ⊤) (y' := a' ⊓ b')
          (by
            simpa [inf_assoc, inf_left_comm, inf_comm] using
              (inf_le_inf_right b (inf_le_left : Y ⊓ a ⊓ a' ≤ Y ⊓ a))) hYaa'bfin)
    have step2 :
        μ (Y ⊓ a ⊓ a' ⊓ b) - μ (Y ⊓ a ⊓ a' ⊓ b ⊓ b') ≤
          μ (Y ⊓ b) - μ (Y ⊓ b ⊓ b') := by
      simpa [inf_assoc, inf_left_comm, inf_comm] using
        (μ.modular_sub (x := Y ⊓ a ⊓ a') (y := Y ⊓ b) (y' := Y ⊓ b ⊓ b')
          (by exact inf_le_left) hYbb'fin)
    have step3 :
        μ (Y ⊓ a ⊓ b) - μ (Y ⊓ a ⊓ a' ⊓ b) ≤
          μ (Y ⊓ a) - μ (Y ⊓ a ⊓ a') := by
      simpa [inf_assoc, inf_left_comm, inf_comm] using
        (μ.modular_sub (x := Y ⊓ b) (y := Y ⊓ a) (y' := Y ⊓ a ⊓ a')
          (by exact inf_le_left) hYaa'fin)
    calc
      μ (Y ⊓ (a ⊓ b)) - μ (Y ⊓ (a ⊓ b) ⊓ (a' ⊓ b'))
          = μ (Y ⊓ a ⊓ b) - μ (Y ⊓ a ⊓ b ⊓ a' ⊓ b') := by
              simp [inf_left_comm, inf_comm]
      _ ≤ μ (Y ⊓ a ⊓ a' ⊓ b) - μ (Y ⊓ a ⊓ a' ⊓ b ⊓ b') +
            (μ (Y ⊓ a ⊓ b) - μ (Y ⊓ a ⊓ a' ⊓ b)) := step1
      _ ≤ (μ (Y ⊓ b) - μ (Y ⊓ b ⊓ b')) + (μ (Y ⊓ a) - μ (Y ⊓ a ⊓ a')) := by
            gcongr
      _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hbblt haalt
      _ = ε := ENNReal.add_halves ε
  · have step1 :
        μ (Y ⊓ a' ⊓ b') - μ (Y ⊓ a ⊓ b ⊓ a' ⊓ b') ≤
          μ (Y ⊓ a ⊓ a' ⊓ b') - μ (Y ⊓ a ⊓ a' ⊓ b' ⊓ b) +
            (μ (Y ⊓ a' ⊓ b') - μ (Y ⊓ a ⊓ a' ⊓ b')) := by
      simpa [inf_assoc, inf_left_comm, inf_comm] using
        (μ.modular_sub_double
          (x := Y ⊓ a' ⊓ b') (x' := Y ⊓ a ⊓ a' ⊓ b') (y := ⊤) (y' := a ⊓ b)
          (by
            simpa [inf_assoc, inf_left_comm, inf_comm] using
              (inf_le_inf_left (Y ⊓ b') (inf_le_right : a ⊓ a' ≤ a'))) hYaa'b'fin)
    have step2 :
        μ (Y ⊓ a ⊓ a' ⊓ b') - μ (Y ⊓ a ⊓ a' ⊓ b' ⊓ b) ≤
          μ (Y ⊓ b') - μ (Y ⊓ b ⊓ b') := by
      simpa [inf_assoc, inf_left_comm, inf_comm] using
        (μ.modular_sub (x := Y ⊓ a ⊓ a') (y := Y ⊓ b') (y' := Y ⊓ b ⊓ b')
          (by
            simpa [inf_assoc, inf_left_comm, inf_comm] using
              (inf_le_left : (Y ⊓ b') ⊓ b ≤ Y ⊓ b')) hYbb'fin)
    have step3 :
        μ (Y ⊓ a' ⊓ b') - μ (Y ⊓ a ⊓ a' ⊓ b') ≤
          μ (Y ⊓ a') - μ (Y ⊓ a ⊓ a') := by
      simpa [inf_assoc, inf_left_comm, inf_comm] using
        (μ.modular_sub (x := Y ⊓ b') (y := Y ⊓ a') (y' := Y ⊓ a ⊓ a')
          (by
            simpa [inf_assoc, inf_left_comm, inf_comm] using
              (inf_le_left : (Y ⊓ a') ⊓ a ≤ Y ⊓ a')) hYaa'fin)
    calc
      μ (Y ⊓ (a' ⊓ b')) - μ (Y ⊓ (a ⊓ b) ⊓ (a' ⊓ b'))
          = μ (Y ⊓ a' ⊓ b') - μ (Y ⊓ a ⊓ b ⊓ a' ⊓ b') := by
              simp [inf_left_comm, inf_comm]
      _ ≤ μ (Y ⊓ a ⊓ a' ⊓ b') - μ (Y ⊓ a ⊓ a' ⊓ b' ⊓ b) +
            (μ (Y ⊓ a' ⊓ b') - μ (Y ⊓ a ⊓ a' ⊓ b')) := step1
      _ ≤ (μ (Y ⊓ b') - μ (Y ⊓ b ⊓ b')) + (μ (Y ⊓ a') - μ (Y ⊓ a ⊓ a')) := by
            gcongr
      _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hbb'lt haa'lt
      _ = ε := ENNReal.add_halves ε

theorem measureCongrRel_sup_congr {μ : SigmaValuation α} {F : OpenFilter α}
    (hfin : outerFilter μ F < ⊤) {a a' b b' : α}
    (ha : measureCongrRel μ F a a') (hb : measureCongrRel μ F b b') :
    measureCongrRel μ F (a ⊔ b) (a' ⊔ b') := by
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have ⟨Y, hY, hYlt⟩ : ∃ Y, F.mem Y ∧ μ Y < outerFilter μ F + ε / 2 := by
    by_contra hall; push_neg at hall
    have : outerFilter μ F + ε / 2 ≤ outerFilter μ F :=
      _root_.le_iInf fun U => _root_.le_iInf fun hU => hall U hU
    exact absurd (ENNReal.lt_add_right hfin.ne hε2.ne') (not_lt.mpr this)
  have hYfin : μ Y < ⊤ := lt_of_lt_of_le hYlt le_top
  have hgap : μ Y - outerFilter μ F < ε / 2 :=
    ENNReal.sub_lt_of_lt_add (outerFilter_le_of_mem hY)
      (add_comm (outerFilter μ F) (ε / 2) ▸ hYlt)
  obtain ⟨haa, haa'⟩ := uniform_of_measureCongrRel ha hY hYfin
  obtain ⟨hbb, hbb'⟩ := uniform_of_measureCongrRel hb hY hYfin
  have haalt : μ (Y ⊓ a) - μ (Y ⊓ a ⊓ a') < ε / 2 := lt_of_le_of_lt haa hgap
  have haa'lt : μ (Y ⊓ a') - μ (Y ⊓ a ⊓ a') < ε / 2 := lt_of_le_of_lt haa' hgap
  have hbblt : μ (Y ⊓ b) - μ (Y ⊓ b ⊓ b') < ε / 2 := lt_of_le_of_lt hbb hgap
  have hbb'lt : μ (Y ⊓ b') - μ (Y ⊓ b ⊓ b') < ε / 2 := lt_of_le_of_lt hbb' hgap
  have sup_diff_le :
      ∀ {x y z : α}, μ (x ⊓ z) < ⊤ → μ (y ⊓ z) < ⊤ →
        μ (x ⊔ y) - μ ((x ⊔ y) ⊓ z) ≤
          (μ x - μ (x ⊓ z)) + (μ y - μ (y ⊓ z)) := by
    intro x y z hxzfin hyzfin
    have hxyzfin : μ (x ⊓ y ⊓ z) < ⊤ := lt_of_le_of_lt
      (μ.mono (by simpa [inf_assoc] using (inf_le_inf_right z (inf_le_left : x ⊓ y ≤ x)))) hxzfin
    have hxy_le : x ⊓ y ⊓ z ≤ x ⊓ y := by
      simpa [inf_assoc] using (inf_le_left : (x ⊓ y) ⊓ z ≤ x ⊓ y)
    have hxz_le : x ⊓ z ≤ x := inf_le_left
    have hyz_le : y ⊓ z ≤ y := inf_le_left
    have hmodz := μ.modular (x ⊓ z) (y ⊓ z)
    have hjoin : (x ⊓ z) ⊔ (y ⊓ z) = (x ⊔ y) ⊓ z := by
      simpa [inf_assoc, inf_left_comm, inf_comm] using (SigmaFrame.inf_sup_left z x y).symm
    have hmeet : (x ⊓ z) ⊓ (y ⊓ z) = x ⊓ y ⊓ z := by
      simp [inf_left_comm, inf_comm]
    rw [hjoin, hmeet] at hmodz
    rw [tsub_le_iff_right]
    have hmain :
        μ (x ⊓ y ⊓ z) + μ (x ⊔ y) ≤
          μ (x ⊓ y ⊓ z) + (((μ x - μ (x ⊓ z)) + (μ y - μ (y ⊓ z))) + μ ((x ⊔ y) ⊓ z)) := by
      calc
        μ (x ⊓ y ⊓ z) + μ (x ⊔ y)
            ≤ μ (x ⊓ y) + μ (x ⊔ y) := by
                simpa [add_comm, add_left_comm, add_assoc] using
                  add_le_add_left (μ.mono hxy_le) (μ (x ⊔ y))
        _ = μ x + μ y := by rw [add_comm, μ.modular x y]
        _ = ((μ x - μ (x ⊓ z)) + μ (x ⊓ z)) + ((μ y - μ (y ⊓ z)) + μ (y ⊓ z)) := by
              rw [tsub_add_cancel_of_le (μ.mono hxz_le), tsub_add_cancel_of_le (μ.mono hyz_le)]
        _ = (((μ x - μ (x ⊓ z)) + (μ y - μ (y ⊓ z))) + (μ (x ⊓ z) + μ (y ⊓ z))) := by
              ac_rfl
        _ = ((μ x - μ (x ⊓ z)) + (μ y - μ (y ⊓ z))) +
              (μ ((x ⊔ y) ⊓ z) + μ (x ⊓ y ⊓ z)) := by rw [hmodz]
        _ = μ (x ⊓ y ⊓ z) + (((μ x - μ (x ⊓ z)) + (μ y - μ (y ⊓ z))) + μ ((x ⊔ y) ⊓ z)) := by
              ac_rfl
    exact ENNReal.le_of_add_le_add_left hxyzfin.ne hmain
  refine ⟨Y, hY, hYfin, ?_, ?_⟩
  · have hYaZfin : μ ((Y ⊓ a) ⊓ (a' ⊔ b')) < ⊤ := lt_of_le_of_lt
      (μ.mono (le_trans inf_le_left inf_le_left)) hYfin
    have hYbZfin : μ ((Y ⊓ b) ⊓ (a' ⊔ b')) < ⊤ := lt_of_le_of_lt
      (μ.mono (le_trans inf_le_left inf_le_left)) hYfin
    have step :
        μ ((Y ⊓ a) ⊔ (Y ⊓ b)) - μ (((Y ⊓ a) ⊔ (Y ⊓ b)) ⊓ (a' ⊔ b')) ≤
          (μ (Y ⊓ a) - μ ((Y ⊓ a) ⊓ (a' ⊔ b'))) +
            (μ (Y ⊓ b) - μ ((Y ⊓ b) ⊓ (a' ⊔ b'))) :=
      sup_diff_le hYaZfin hYbZfin
    calc
      μ (Y ⊓ (a ⊔ b)) - μ (Y ⊓ (a ⊔ b) ⊓ (a' ⊔ b'))
          = μ ((Y ⊓ a) ⊔ (Y ⊓ b)) - μ (((Y ⊓ a) ⊔ (Y ⊓ b)) ⊓ (a' ⊔ b')) := by
              rw [SigmaFrame.inf_sup_left Y a b]
      _ ≤ (μ (Y ⊓ a) - μ ((Y ⊓ a) ⊓ (a' ⊔ b'))) +
            (μ (Y ⊓ b) - μ ((Y ⊓ b) ⊓ (a' ⊔ b'))) := step
      _ ≤ (μ (Y ⊓ a) - μ (Y ⊓ a ⊓ a')) + (μ (Y ⊓ b) - μ (Y ⊓ b ⊓ b')) := by
            gcongr
            · exact μ.mono (by
                simpa [inf_assoc, inf_left_comm, inf_comm] using
                  (inf_le_inf_left (Y ⊓ a) le_sup_left : (Y ⊓ a) ⊓ a' ≤ (Y ⊓ a) ⊓ (a' ⊔ b')))
            · exact μ.mono (by
                simpa [inf_assoc, inf_left_comm, inf_comm] using
                  (inf_le_inf_left (Y ⊓ b) le_sup_right : (Y ⊓ b) ⊓ b' ≤ (Y ⊓ b) ⊓ (a' ⊔ b')))
      _ < ε / 2 + ε / 2 := ENNReal.add_lt_add haalt hbblt
      _ = ε := ENNReal.add_halves ε
  · have hYaZfin : μ ((Y ⊓ a') ⊓ (a ⊔ b)) < ⊤ := lt_of_le_of_lt
      (μ.mono (le_trans inf_le_left inf_le_left)) hYfin
    have hYbZfin : μ ((Y ⊓ b') ⊓ (a ⊔ b)) < ⊤ := lt_of_le_of_lt
      (μ.mono (le_trans inf_le_left inf_le_left)) hYfin
    have step :
        μ ((Y ⊓ a') ⊔ (Y ⊓ b')) - μ (((Y ⊓ a') ⊔ (Y ⊓ b')) ⊓ (a ⊔ b)) ≤
          (μ (Y ⊓ a') - μ ((Y ⊓ a') ⊓ (a ⊔ b))) +
            (μ (Y ⊓ b') - μ ((Y ⊓ b') ⊓ (a ⊔ b))) :=
      sup_diff_le hYaZfin hYbZfin
    calc
      μ (Y ⊓ (a' ⊔ b')) - μ (Y ⊓ (a ⊔ b) ⊓ (a' ⊔ b'))
          = μ ((Y ⊓ a') ⊔ (Y ⊓ b')) - μ (((Y ⊓ a') ⊔ (Y ⊓ b')) ⊓ (a ⊔ b)) := by
              rw [SigmaFrame.inf_sup_left Y a' b']
              congr 1
              simp [SigmaFrame.inf_sup_left, inf_left_comm, inf_comm, sup_left_comm, sup_assoc]
      _ ≤ (μ (Y ⊓ a') - μ ((Y ⊓ a') ⊓ (a ⊔ b))) +
            (μ (Y ⊓ b') - μ ((Y ⊓ b') ⊓ (a ⊔ b))) := step
      _ ≤ (μ (Y ⊓ a') - μ (Y ⊓ a ⊓ a')) + (μ (Y ⊓ b') - μ (Y ⊓ b ⊓ b')) := by
            gcongr
            · exact μ.mono (by
                simpa [inf_assoc, inf_left_comm, inf_comm] using
                  (inf_le_inf_left (Y ⊓ a') le_sup_left : (Y ⊓ a') ⊓ a ≤ (Y ⊓ a') ⊓ (a ⊔ b)))
            · exact μ.mono (by
                simpa [inf_assoc, inf_left_comm, inf_comm] using
                  (inf_le_inf_left (Y ⊓ b') le_sup_right : (Y ⊓ b') ⊓ b ≤ (Y ⊓ b') ⊓ (a ⊔ b)))
      _ < ε / 2 + ε / 2 := ENNReal.add_lt_add haa'lt hbb'lt
      _ = ε := ENNReal.add_halves ε

/-! ### Congruence with σSup -/

theorem measureCongrRel_σSup_congr {μ : SigmaValuation α} {F : OpenFilter α}
    (hfin : outerFilter μ F < ⊤) {f g : ℕ → α}
    (h : ∀ i, measureCongrRel μ F (f i) (g i)) :
    measureCongrRel μ F (σSup f) (σSup g) := by
  apply measureCongrRel_of_uniform hfin
  intro W hW hWfin
  let pf : ℕ → α := partialSup f
  let pg : ℕ → α := partialSup g
  have hpartial : ∀ n, measureCongrRel μ F (pf n) (pg n) := by
    intro n
    induction n with
    | zero =>
        simpa [pf, pg, partialSup_zero] using measureCongrRel_refl hfin (⊥ : α)
    | succ n ih =>
        simpa [pf, pg, partialSup_succ] using
          measureCongrRel_sup_congr hfin (h n) ih
  have hstable := stablySigmaContinuous_of_sigmaFrame μ
  have hpfmono : Monotone pf := by simpa [pf] using partialSup_mono f
  have hpgmono : Monotone pg := by simpa [pg] using partialSup_mono g
  have hdiagmono : Monotone (fun n => pf n ⊓ pg n) := by
    intro n m hnm
    exact inf_le_inf (hpfmono hnm) (hpgmono hnm)
  have hdiag :
      σSup pf ⊓ σSup pg = σSup (fun n => pf n ⊓ pg n) := by
    apply le_antisymm
    · rw [SigmaFrame.σSup_inf_eq]
      apply σSup_le
      intro n
      rw [SigmaFrame.inf_σSup_eq]
      apply σSup_le
      intro m
      exact le_trans (inf_le_inf (hpfmono (Nat.le_max_left _ _)) (hpgmono (Nat.le_max_right _ _)))
        (le_σSup (fun k => pf k ⊓ pg k) (max n m))
    · apply σSup_le
      intro n
      exact inf_le_inf (le_σSup pf n) (le_σSup pg n)
  have hμf : μ (W ⊓ σSup f) = ⨆ n, μ (W ⊓ pf n) := by
    rw [σSup_eq_σSup_partialSup f]
    simpa [pf] using hstable W pf hpfmono
  have hμg : μ (W ⊓ σSup g) = ⨆ n, μ (W ⊓ pg n) := by
    rw [σSup_eq_σSup_partialSup g]
    simpa [pg] using hstable W pg hpgmono
  have hμfg : μ (W ⊓ σSup f ⊓ σSup g) = ⨆ n, μ (W ⊓ pf n ⊓ pg n) := by
    rw [σSup_eq_σSup_partialSup f, σSup_eq_σSup_partialSup g]
    have hstableDiag := hstable W (fun n => pf n ⊓ pg n) hdiagmono
    calc
      μ (W ⊓ σSup (partialSup f) ⊓ σSup (partialSup g))
          = μ (W ⊓ (σSup (partialSup f) ⊓ σSup (partialSup g))) := by
              simp [inf_assoc]
      _ = μ (W ⊓ σSup (fun n => pf n ⊓ pg n)) := by
            rw [show σSup (partialSup f) ⊓ σSup (partialSup g) = σSup (fun n => pf n ⊓ pg n) by
              simpa [pf, pg] using hdiag]
      _ = ⨆ n, μ (W ⊓ pf n ⊓ pg n) := by
            simpa [pf, pg, inf_assoc, inf_left_comm, inf_comm] using hstableDiag
  constructor
  · rw [hμf, hμfg]
    rw [tsub_le_iff_right]
    have hmono_c : Monotone (fun n => μ (W ⊓ pf n ⊓ pg n)) := by
      intro n m hnm
      exact μ.mono (by simpa [inf_assoc] using inf_le_inf_left W (hdiagmono hnm))
    have hpoint : ∀ n, μ (W ⊓ pf n) ≤
        (μ W - outerFilter μ F) + μ (W ⊓ pf n ⊓ pg n) := by
      intro n
      obtain ⟨hu, _⟩ := uniform_of_measureCongrRel (hpartial n) hW hWfin
      simpa [pf, pg, inf_assoc, inf_left_comm, inf_comm] using
        (tsub_le_iff_right.mp hu)
    calc
      ⨆ n, μ (W ⊓ pf n) ≤ ⨆ n, ((μ W - outerFilter μ F) + μ (W ⊓ pf n ⊓ pg n)) := by
            apply _root_.iSup_le
            intro n
            exact le_iSup_of_le n (hpoint n)
      _ = (μ W - outerFilter μ F) + ⨆ n, μ (W ⊓ pf n ⊓ pg n) := by
            simpa using
              (ENNReal.iSup_add_iSup_of_monotone
                (f := fun _ : ℕ => μ W - outerFilter μ F)
                (g := fun n => μ (W ⊓ pf n ⊓ pg n))
                monotone_const hmono_c).symm
  · rw [hμg, hμfg]
    rw [tsub_le_iff_right]
    have hmono_c : Monotone (fun n => μ (W ⊓ pf n ⊓ pg n)) := by
      intro n m hnm
      exact μ.mono (by simpa [inf_assoc] using inf_le_inf_left W (hdiagmono hnm))
    have hpoint : ∀ n, μ (W ⊓ pg n) ≤
        (μ W - outerFilter μ F) + μ (W ⊓ pf n ⊓ pg n) := by
      intro n
      obtain ⟨_, hv⟩ := uniform_of_measureCongrRel (hpartial n) hW hWfin
      simpa [pf, pg, inf_assoc, inf_left_comm, inf_comm] using
        (tsub_le_iff_right.mp hv)
    calc
      ⨆ n, μ (W ⊓ pg n) ≤ ⨆ n, ((μ W - outerFilter μ F) + μ (W ⊓ pf n ⊓ pg n)) := by
            apply _root_.iSup_le
            intro n
            exact le_iSup_of_le n (hpoint n)
      _ = (μ W - outerFilter μ F) + ⨆ n, μ (W ⊓ pf n ⊓ pg n) := by
            simpa using
              (ENNReal.iSup_add_iSup_of_monotone
                (f := fun _ : ℕ => μ W - outerFilter μ F)
                (g := fun n => μ (W ⊓ pf n ⊓ pg n))
                monotone_const hmono_c).symm

/-! ### The bundled σ-congruence -/

/-- **Proposition 5.5**: The measure-induced congruence `r(F)` for a finite-measure
filter `F`. -/
noncomputable def measureCongr (μ : SigmaValuation α)
    (F : OpenFilter α) (hfin : outerFilter μ F < ⊤) : SigmaCongr α where
  rel := measureCongrRel μ F
  equiv := ⟨measureCongrRel_refl hfin,
    fun h => measureCongrRel_symm h,
    fun h₁ h₂ => measureCongrRel_trans hfin h₁ h₂⟩
  inf_congr ha hb := measureCongrRel_inf_congr hfin ha hb
  σSup_congr h := measureCongrRel_σSup_congr hfin h

/-! ### r(F) ≤ filterMeet F -/

/-- `r(F) ≤ filterMeet F`: the measure-induced sublocale is contained in ⋂F. -/
theorem measureCongr_le_filterMeet (μ : SigmaValuation α)
    {F : OpenFilter α} (hfin : outerFilter μ F < ⊤) :
    measureCongr μ F hfin ≤ filterMeet F := by
  apply le_filterMeet
  intro W hW a b (hab : a ⊓ W = b ⊓ W) ε hε
  obtain ⟨W₀, hW₀, hW₀fin⟩ := exists_finite_mem_of_outerFilter_lt_top hfin
  -- Use W ⊓ W₀: in F, finite measure, and a ⊓ W = b ⊓ W kills the differences
  have heq : (W ⊓ W₀) ⊓ a = (W ⊓ W₀) ⊓ b := by
    have := fun x => show W ⊓ W₀ ⊓ x = W₀ ⊓ (x ⊓ W) by grind
    rw [this a, hab, this b]
  have hab1 : (W ⊓ W₀) ⊓ a ⊓ b = (W ⊓ W₀) ⊓ a := by rw [heq]; grind
  have hab2 : (W ⊓ W₀) ⊓ a ⊓ b = (W ⊓ W₀) ⊓ b := by
    rw [show (W ⊓ W₀) ⊓ a ⊓ b = (W ⊓ W₀) ⊓ b ⊓ a from by grind,
        ← heq]; grind
  refine ⟨W ⊓ W₀, F.inf_mem' hW hW₀, lt_of_le_of_lt (μ.mono inf_le_right) hW₀fin, ?_, ?_⟩
  · rw [hab1, tsub_self]; exact hε
  · rw [hab2, tsub_self]; exact hε

/-! ### μ*(r(F)) = μ°(F) -/

/-- `outerSub μ (measureCongr μ F hfin) = outerFilter μ F`. -/
theorem outerSub_measureCongr (μ : SigmaValuation α)
    {F : OpenFilter α} (hfin : outerFilter μ F < ⊤) :
    outerSub μ (measureCongr μ F hfin) = outerFilter μ F := by
  apply le_antisymm
  · -- ≤: r(F) ≤ filterMeet F, so neighFilter(r(F)) ≤ F, so outerSub ≤ outerFilter
    exact outerFilter_mono μ
      (neighFilter_le_of_le_filterMeet (measureCongr_le_filterMeet μ hfin))
  · -- ≥: For each open nbhd V of r(F), show μ(V) ≥ μ°(F).
    rw [outerSub]
    apply _root_.le_iInf; intro V; apply _root_.le_iInf; intro hV
    -- hV : measureCongr μ F hfin ≤ openSub V
    -- Since (openSub V).rel ⊤ V (as ⊤ ⊓ V = V ⊓ V), we get measureCongrRel μ F ⊤ V
    have hrelTV : measureCongrRel μ F ⊤ V := hV ⊤ V (show ⊤ ⊓ V = V ⊓ V by simp)
    -- Use le_of_forall_pos_le_add: for any ε > 0, μ°(F) ≤ μ(V) + ε
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    obtain ⟨W, hW, hWfin, h₁, _⟩ := hrelTV ε (by exact_mod_cast hε)
    -- h₁ : μ(W ⊓ ⊤) - μ(W ⊓ ⊤ ⊓ V) < ε, simplify tops
    simp only [inf_top_eq] at h₁
    -- h₁ : μ W - μ (W ⊓ V) < ε
    -- μ(W ⊓ V) ≤ μ(W) < ⊤ so μ(W) < μ(W ⊓ V) + ε
    have hWV_ne : μ (W ⊓ V) ≠ ⊤ :=
      (lt_of_le_of_lt (μ.mono inf_le_left) hWfin).ne
    calc outerFilter μ F
        ≤ μ W := outerFilter_le_of_mem hW
      _ ≤ μ (W ⊓ V) + (μ W - μ (W ⊓ V)) := by
          rw [add_comm]; exact (tsub_add_cancel_of_le (μ.mono inf_le_left)).symm.le
      _ ≤ μ (W ⊓ V) + ↑ε := by gcongr
      _ ≤ μ V + ↑ε := by gcongr; exact μ.mono inf_le_right

end SigmaValuation
