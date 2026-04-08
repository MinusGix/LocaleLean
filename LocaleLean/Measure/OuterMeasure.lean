/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.Measure.SigmaValuation
import LocaleLean.OpenFilter
import LocaleLean.Fitted
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Outer measure on filters and sublocales

Given a σ-valuation `μ` on a σ-frame `O(X)`, we define:

- The **outer measure on filters** `μ°(F) = ⨅ {μ(U) | U ∈ F}` (Simpson, Section 5).
- The **outer measure on sublocales** `μ*(Y) = μ°(N(Y)) = ⨅ {μ(U) | Y ≤ openSub U}`.

## Main definitions

* `SigmaValuation.outerFilter μ F` — `μ°(F) = ⨅ U with F.mem U, μ U`
* `SigmaValuation.outerSub μ Y` — `μ*(Y) = μ°(N(Y))`

## References

* [A. Simpson, *Measure, Randomness, and Sublocales*][simpson2011], Section 5
-/

universe u

open SigmaCompleteLattice SigmaCongr OpenFilter ENNReal

namespace SigmaValuation

variable {α : Type u} [SigmaFrame α]

/-! ### Outer measure on filters -/

/-- The outer measure on filters: `μ°(F) = ⨅ {μ(U) | F.mem U}`. -/
noncomputable def outerFilter (μ : SigmaValuation α) (F : OpenFilter α) : ℝ≥0∞ :=
  iInf fun (U : α) => iInf fun (_ : F.mem U) => μ.toFun U

/-- `μ°` is antitone: `F ≤ G → μ°(F) ≤ μ°(G)`. -/
theorem outerFilter_mono (μ : SigmaValuation α) {F G : OpenFilter α}
    (h : F ≤ G) : outerFilter μ F ≤ outerFilter μ G := by
  apply le_iInf₂; intro U hG
  exact le_trans (iInf₂_le U (h U hG)) (le_refl _)

/-- `μ°` on a principal filter: `μ°(↑U) = μ(U)`. -/
theorem outerFilter_principalFilter (μ : SigmaValuation α) (U : α) :
    outerFilter μ (principalFilter U) = μ U := by
  apply le_antisymm
  · exact iInf₂_le U (le_refl U)
  · apply le_iInf₂; intro V (hV : U ≤ V); exact μ.mono hV

/-- `μ°(⊥) = 0`: the improper filter (containing ⊥) has outer measure 0. -/
theorem outerFilter_bot (μ : SigmaValuation α) :
    outerFilter μ ⊥ = 0 := by
  apply le_antisymm
  · exact le_trans (iInf₂_le ⊥ trivial) (le_of_eq μ.map_bot)
  · exact zero_le _

/-! ### Modularity of μ° (Prop 5.2)

The outer measure μ° is modular: `μ°(F) + μ°(G) = μ°(F ⊔ G) + μ°(F ⊓ G)`.
Both directions use the modularity of μ on opens and the infimum-addition
distributivity in ENNReal. -/

/-- ≥ direction: `μ°(F ⊔ G) + μ°(F ⊓ G) ≤ μ°(F) + μ°(G)`.

For any `U ∈ F, V ∈ G`: `U ⊔ V ∈ F ⊔ G`, `U ⊓ V ∈ F ⊓ G`, so
`μ°(F ⊔ G) + μ°(F ⊓ G) ≤ μ(U ⊔ V) + μ(U ⊓ V) = μ(U) + μ(V)`. -/
theorem outerFilter_modular_ge (μ : SigmaValuation α) (F G : OpenFilter α) :
    outerFilter μ (F ⊔ G) + outerFilter μ (F ⊓ G) ≤
    outerFilter μ F + outerFilter μ G := by
  -- Suffices: for all U ∈ F, V ∈ G, LHS ≤ μ(U) + μ(V)
  suffices h : ∀ U, F.mem U → ∀ V, G.mem V →
      outerFilter μ (F ⊔ G) + outerFilter μ (F ⊓ G) ≤
        μ.toFun U + μ.toFun V by
    calc outerFilter μ (F ⊔ G) + outerFilter μ (F ⊓ G)
        ≤ ⨅ (U : α) (_ : F.mem U), ⨅ (V : α) (_ : G.mem V),
            (μ.toFun U + μ.toFun V) :=
          le_iInf₂ fun U hU => le_iInf₂ fun V hV => h U hU V hV
      _ = outerFilter μ F + outerFilter μ G := by
          conv_rhs => rw [show outerFilter μ F = ⨅ (U : α) (_ : F.mem U),
            μ.toFun U from rfl, show outerFilter μ G = ⨅ (V : α) (_ : G.mem V),
            μ.toFun V from rfl]
          rw [ENNReal.iInf₂_add]; simp_rw [ENNReal.add_iInf₂]
  intro U hU V hV
  calc outerFilter μ (F ⊔ G) + outerFilter μ (F ⊓ G)
      ≤ μ.toFun (U ⊔ V) + μ.toFun (U ⊓ V) :=
        add_le_add
          (iInf₂_le (U ⊔ V) ⟨F.upward' hU le_sup_left, G.upward' hV le_sup_right⟩)
          (iInf₂_le (U ⊓ V) ⟨U, hU, V, hV, le_refl _⟩)
    _ = μ.toFun U + μ.toFun V := (μ.modular U V).symm

/-- ≤ direction: `μ°(F) + μ°(G) ≤ μ°(F ⊔ G) + μ°(F ⊓ G)`. -/
theorem outerFilter_modular_le (μ : SigmaValuation α) (F G : OpenFilter α) :
    outerFilter μ F + outerFilter μ G ≤
    outerFilter μ (F ⊔ G) + outerFilter μ (F ⊓ G) := by
  suffices h : ∀ W, (F ⊔ G).mem W → ∀ Z, (F ⊓ G).mem Z →
      outerFilter μ F + outerFilter μ G ≤ μ.toFun W + μ.toFun Z by
    calc outerFilter μ F + outerFilter μ G
        ≤ ⨅ (W : α) (_ : (F ⊔ G).mem W), ⨅ (Z : α) (_ : (F ⊓ G).mem Z),
            (μ.toFun W + μ.toFun Z) :=
          le_iInf₂ fun W hW => le_iInf₂ fun Z hZ => h W hW Z hZ
      _ = outerFilter μ (F ⊔ G) + outerFilter μ (F ⊓ G) := by
          conv_rhs => rw [show outerFilter μ (F ⊔ G) =
            ⨅ (W : α) (_ : (F ⊔ G).mem W), μ.toFun W from rfl,
            show outerFilter μ (F ⊓ G) =
            ⨅ (Z : α) (_ : (F ⊓ G).mem Z), μ.toFun Z from rfl]
          rw [ENNReal.iInf₂_add]; simp_rw [ENNReal.add_iInf₂]
  intro W ⟨hWF, hWG⟩ Z ⟨U, hU, V, hV, hUV_le⟩
  calc outerFilter μ F + outerFilter μ G
      ≤ μ.toFun (W ⊓ U) + μ.toFun (W ⊓ V) :=
        add_le_add (iInf₂_le _ (F.inf_mem' hWF hU)) (iInf₂_le _ (G.inf_mem' hWG hV))
    _ = μ.toFun ((W ⊓ U) ⊔ (W ⊓ V)) + μ.toFun ((W ⊓ U) ⊓ (W ⊓ V)) :=
        μ.modular (W ⊓ U) (W ⊓ V)
    _ = μ.toFun (W ⊓ (U ⊔ V)) + μ.toFun (W ⊓ (U ⊓ V)) := by
        rw [SigmaFrame.inf_sup_left, inf_inf_inf_comm, inf_idem]
    _ ≤ μ.toFun W + μ.toFun Z :=
        add_le_add (μ.mono inf_le_left) (μ.mono (le_trans inf_le_right hUV_le))

/-- **Prop 5.2 (modularity)**: `μ°(F) + μ°(G) = μ°(F ⊔ G) + μ°(F ⊓ G)`. -/
theorem outerFilter_modular (μ : SigmaValuation α) (F G : OpenFilter α) :
    outerFilter μ F + outerFilter μ G =
    outerFilter μ (F ⊔ G) + outerFilter μ (F ⊓ G) :=
  le_antisymm (outerFilter_modular_le μ F G) (outerFilter_modular_ge μ F G)

/-! ### σ-continuity of μ° (Prop 5.2 continued)

For an ascending chain `F₀ ≤ F₁ ≤ ...` in the ⊇ order (shrinking filters),
`μ°(⨆ Fᵢ) = ⨆ μ°(Fᵢ)`.

The ≥ direction follows from monotonicity. The ≤ direction requires Simpson's
telescoping induction (equations 15-19): pick Uᵢ ∈ Fᵢ near μ°(Fᵢ), form
partial sups, use modularity + σ-continuity of μ to pass to the limit. -/

/-- ≥ direction of σ-continuity: `⨆ μ°(Fᵢ) ≤ μ°(σSup F)`.
From monotonicity: each `Fᵢ ≤ σSup F`, so `μ°(Fᵢ) ≤ μ°(σSup F)`. -/
theorem outerFilter_σcontinuous_ge (μ : SigmaValuation α) {F : ℕ → OpenFilter α}
    (_hF : Monotone F) : ⨆ i, outerFilter μ (F i) ≤
    outerFilter μ (SigmaCompleteLattice.σSup F) := by
  apply @_root_.iSup_le _ _ _; intro i
  exact outerFilter_mono μ (SigmaCompleteLattice.le_σSup F i)

/-- ≤ direction of σ-continuity for μ° (Simpson, equations 15-19).

**Proof outline**: Use `ENNReal.le_of_forall_pos_le_add`. Given `ε > 0`:
1. For each `i`, pick `Vᵢ ∈ Fᵢ` with `μ(Vᵢ) < μ°(Fᵢ) + ε · 2⁻⁽ⁱ⁺¹⁾`
   (from `biInf_lt_iff` since `μ°(Fᵢ) < μ°(Fᵢ) + ε · 2⁻⁽ⁱ⁺¹⁾`).
2. Define partial sups `Sₙ = V₀ ⊔ V₁ ⊔ ··· ⊔ Vₙ`. Then `Sₙ ∈ Fₙ` (since
   each `Vⱼ ∈ Fⱼ ⊆ Fₙ` for `j ≤ n`, and filters are upward-closed under `⊔`).
3. **Induction on n**: `μ(Sₙ) ≤ μ°(Fₙ) + ε · (1 - 2⁻⁽ⁿ⁺¹⁾)`.
   - Base: `μ(S₀) = μ(V₀) < μ°(F₀) + ε/2`.
   - Step: By modularity, `μ(Sₙ₊₁) = μ(Sₙ) + μ(Vₙ₊₁) - μ(Sₙ ⊓ Vₙ₊₁)`.
     Since `Sₙ ⊓ Vₙ₊₁ ∈ Fₙ`, we have `μ(Sₙ ⊓ Vₙ₊₁) ≥ μ°(Fₙ)`.
     Substituting: `μ(Sₙ₊₁) ≤ μ°(Fₙ₊₁) + ε · (1 - 2⁻⁽ⁿ⁺²⁾)`.
4. `σSup S ∈ Fₙ` for all `n` (upward closure), so `σSup S ∈ ⋂ Fᵢ = σSup F`.
5. `μ°(σSup F) ≤ μ(σSup S) = ⨆ μ(Sₙ) ≤ ⨆ μ°(Fₙ) + ε`.

**Key Mathlib lemmas needed**: `biInf_lt_iff`, `ENNReal.le_of_forall_pos_le_add`,
`μ.modular`, `μ.σcontinuous`, `ENNReal.le_sub_of_add_le_left`. -/
theorem outerFilter_σcontinuous_le (μ : SigmaValuation α) {F : ℕ → OpenFilter α}
    (hF : Monotone F) : outerFilter μ (SigmaCompleteLattice.σSup F) ≤
    ⨆ i, outerFilter μ (F i) := by
  let g : ℕ → ℝ≥0∞ := fun i => outerFilter μ (F i)
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε hfin
  let r : ℝ≥0∞ := 2⁻¹
  let δ : ℕ → ℝ≥0∞ := fun i => ε * r ^ (i + 1)
  let E : ℕ → ℝ≥0∞ := fun n => ∑ i ∈ Finset.range (n + 1), δ i
  have hg_fin : ∀ i, g i < ⊤ := by
    intro i
    exact lt_of_le_of_lt (le_iSup g i) hfin
  have hr_ne_zero : r ≠ 0 := by
    simp [r]
  have hδ_pos : ∀ i, 0 < δ i := by
    intro i
    exact ENNReal.mul_pos (by exact_mod_cast hε.ne') (ENNReal.pow_ne_zero hr_ne_zero _)
  have hchoose : ∀ i, ∃ U, (F i).mem U ∧ μ U < g i + δ i := by
    intro i
    have hlt : g i < g i + δ i := by
      exact ENNReal.lt_add_right (hg_fin i).ne (hδ_pos i).ne'
    have hlt' : (⨅ U ∈ {U : α | (F i).mem U}, μ U) < g i + δ i := by
      simpa [g, outerFilter, iInf_subtype']
        using hlt
    obtain ⟨U, hU, hμU⟩ := (biInf_lt_iff).1 hlt'
    exact ⟨U, hU, hμU⟩
  choose V hVmem hVbound using hchoose
  let S : ℕ → α := fun n => partialSup V (n + 1)
  have hS_succ : ∀ n, S (n + 1) = V (n + 1) ⊔ S n := by
    intro n
    simp [S, partialSup_succ]
  have hS_mono : Monotone S := by
    intro m n hmn
    exact partialSup_mono V (Nat.succ_le_succ hmn)
  have hS_mem : ∀ n, (F n).mem (S n) := by
    intro n
    induction n with
    | zero =>
        simpa [S, partialSup_succ, partialSup_zero] using hVmem 0
    | succ n ih =>
        rw [hS_succ]
        exact (F (n + 1)).upward' (hVmem (n + 1)) le_sup_left
  have htel : ∀ n, μ (S n) ≤ g n + E n := by
    intro n
    induction n with
    | zero =>
        have : μ (S 0) < g 0 + E 0 := by
          simpa [S, E, δ, partialSup_succ, partialSup_zero] using hVbound 0
        exact this.le
    | succ n ih =>
        have hVn_mem : (F n).mem (V (n + 1)) :=
          hF (Nat.le_succ n) _ (hVmem (n + 1))
        have hInf_mem : (F n).mem (S n ⊓ V (n + 1)) :=
          (F n).inf_mem' (hS_mem n) hVn_mem
        have houter_inf : g n ≤ μ (S n ⊓ V (n + 1)) := by
          exact iInf₂_le (S n ⊓ V (n + 1)) hInf_mem
        have hmod : μ (S (n + 1)) + μ (S n ⊓ V (n + 1)) =
            μ (S n) + μ (V (n + 1)) := by
          calc
            μ (S (n + 1)) + μ (S n ⊓ V (n + 1))
                = μ (S n ⊔ V (n + 1)) + μ (S n ⊓ V (n + 1)) := by
                    rw [hS_succ, sup_comm]
            _ = μ (S n) + μ (V (n + 1)) := (μ.modular (S n) (V (n + 1))).symm
        have hkey : μ (S (n + 1)) + g n ≤ μ (S n) + μ (V (n + 1)) := by
          calc
            μ (S (n + 1)) + g n ≤ μ (S (n + 1)) + μ (S n ⊓ V (n + 1)) :=
              add_le_add le_rfl houter_inf
            _ = μ (S n) + μ (V (n + 1)) := hmod
        have hsub : μ (S (n + 1)) ≤ μ (S n) + μ (V (n + 1)) - g n :=
          ENNReal.le_sub_of_add_le_right (hg_fin n).ne hkey
        have hsum :
            μ (S n) + μ (V (n + 1)) ≤ (g n + E n) + (g (n + 1) + δ (n + 1)) :=
          add_le_add ih (hVbound (n + 1)).le
        have hmain :
            (μ (S n) + μ (V (n + 1)) - g n) ≤
              ((g n + E n) + (g (n + 1) + δ (n + 1))) - g n :=
          tsub_le_tsub_right hsum (g n)
        refine hsub.trans <| hmain.trans_eq ?_
        calc
          ((g n + E n) + (g (n + 1) + δ (n + 1))) - g n
              = ((g n + E n) - g n) + (g (n + 1) + δ (n + 1)) := by
                  symm
                  exact ENNReal.sub_add_eq_add_sub (le_add_right le_rfl) (hg_fin n).ne
          _ = E n + (g (n + 1) + δ (n + 1)) := by
                rw [ENNReal.sub_eq_of_eq_add_rev (hg_fin n).ne rfl]
          _ = g (n + 1) + (E n + δ (n + 1)) := by ac_rfl
          _ = g (n + 1) + E (n + 1) := by
                simp [E, Finset.sum_range_succ, add_left_comm, add_comm]
  have hE_le : ∀ n, E n ≤ ε := by
    intro n
    calc
      E n ≤ ∑' i, δ i := ENNReal.sum_le_tsum _
      _ = ε * ∑' i, r ^ (i + 1) := by
            simp [δ, ENNReal.tsum_mul_left]
      _ = ε := by
            rw [ENNReal.tsum_geometric_add_one]
            have hr_one : r * (1 - r)⁻¹ = 1 := by
              simp [r, ENNReal.inv_mul_cancel]
            rw [hr_one, mul_one]
  have hS_sigma_mem : (SigmaCompleteLattice.σSup F).mem (SigmaCompleteLattice.σSup S) := by
    change (sSup (Set.range F)).mem (SigmaCompleteLattice.σSup S)
    rw [OpenFilter.sSup_mem_iff]
    intro G hG
    rcases hG with ⟨i, rfl⟩
    exact (F i).upward' (hS_mem i) (SigmaCompleteLattice.le_σSup S i)
  calc
    outerFilter μ (SigmaCompleteLattice.σSup F)
        ≤ μ (SigmaCompleteLattice.σSup S) :=
          iInf₂_le (SigmaCompleteLattice.σSup S) hS_sigma_mem
    _ = ⨆ n, μ (S n) := μ.σcontinuous hS_mono
    _ ≤ (⨆ i, g i) + ε := by
          apply @_root_.iSup_le _ _ _
          intro n
          calc
            μ (S n) ≤ g n + E n := htel n
            _ ≤ g n + ε := by
                  simpa [add_comm] using add_le_add_left (hE_le n) (g n)
            _ ≤ (⨆ i, g i) + ε := by
                  simpa [add_comm] using add_le_add_left (le_iSup g n) ε

/-- **Prop 5.2 (σ-continuity)**: `μ°(σSup F) = ⨆ μ°(Fᵢ)` for ascending `F`. -/
theorem outerFilter_σcontinuous (μ : SigmaValuation α) {F : ℕ → OpenFilter α}
    (hF : Monotone F) : outerFilter μ (SigmaCompleteLattice.σSup F) =
    ⨆ i, outerFilter μ (F i) :=
  le_antisymm (outerFilter_σcontinuous_le μ hF)
    (outerFilter_σcontinuous_ge μ hF)

/-! ### μ° as a SigmaValuation on OpenFilter

Package the Prop 5.2 results into a `SigmaValuation` instance. This gives us
automatic access to all Section 2 API (Lemmas 2.5-2.10, stable σ-continuity, etc.)
for the outer measure on filters. -/

/-- **Prop 5.2**: The outer measure `μ°` is a σ-continuous modular valuation
on `Fil(O(X))`. -/
noncomputable def outerFilterValuation (μ : SigmaValuation α) :
    SigmaValuation (OpenFilter α) where
  toFun := outerFilter μ
  map_bot' := outerFilter_bot μ
  monotone' := fun _ _ h => outerFilter_mono μ h
  modular' F G := outerFilter_modular μ F G
  σcontinuous' _F hF := outerFilter_σcontinuous μ hF

/-! ### Outer measure on sublocales -/

/-- The outer measure on sublocales: `μ*(Y) = μ°(N(Y))`. -/
noncomputable def outerSub (μ : SigmaValuation α) (Y : SigmaCongr α) : ℝ≥0∞ :=
  outerFilter μ (neighFilter Y)

/-- `μ*` is monotone: `Y ≤ Z → μ*(Y) ≤ μ*(Z)`.
Smaller sublocales have more open neighbourhoods, smaller infimum. -/
theorem outerSub_mono (μ : SigmaValuation α) {Y Z : SigmaCongr α}
    (h : Y ≤ Z) : outerSub μ Y ≤ outerSub μ Z :=
  outerFilter_mono μ (neighFilter_mono h)

/-- `μ*(openSub U) = μ(U)`: outer measure agrees with μ on opens. -/
theorem outerSub_openSub (μ : SigmaValuation α) (U : α) :
    outerSub μ (openSub U) = μ U := by
  change outerFilter μ (neighFilter (openSub U)) = μ U
  have : neighFilter (openSub U) = principalFilter U := by
    ext V; exact neighFilter_openSub U V
  rw [this]; exact outerFilter_principalFilter μ U

/-- `μ*(⊤) = μ(⊤)`. -/
theorem outerSub_top (μ : SigmaValuation α) : outerSub μ ⊤ = μ ⊤ := by
  show outerSub μ ⊤ = μ ⊤
  have h : openSub (⊤ : α) = (⊤ : SigmaCongr α) :=
    le_antisymm openSub_top_le le_openSub_top
  calc outerSub μ ⊤ = outerSub μ (openSub ⊤) := by rw [h]
    _ = μ ⊤ := outerSub_openSub μ ⊤

/-- `μ*(⊥) = 0`. -/
theorem outerSub_bot (μ : SigmaValuation α) : outerSub μ ⊥ = 0 := by
  have h : openSub (⊥ : α) = (⊥ : SigmaCongr α) :=
    le_antisymm le_openSub_bot openSub_bot_le
  calc outerSub μ ⊥ = outerSub μ (openSub ⊥) := by rw [h]
    _ = μ ⊥ := outerSub_openSub μ ⊥
    _ = 0 := μ.map_bot

/-- `μ*(Y) ≤ μ(U)` for any open neighbourhood `U` of `Y`. -/
theorem outerSub_le_of_le (μ : SigmaValuation α) {Y : SigmaCongr α}
    {U : α} (h : Y ≤ openSub U) : outerSub μ Y ≤ μ U := by
  change outerFilter μ (neighFilter Y) ≤ _
  exact iInf₂_le U h

/-- `μ*(Y) ≤ μ(⊤)` for any sublocale. -/
theorem outerSub_le_top (μ : SigmaValuation α) (Y : SigmaCongr α) :
    outerSub μ Y ≤ μ ⊤ :=
  outerSub_le_of_le μ (le_trans (le_top (a := Y)) le_openSub_top)

end SigmaValuation
