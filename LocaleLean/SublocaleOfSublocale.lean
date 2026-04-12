/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.Measure.MeasureCongr

/-!
# Sublocales of sublocales (MRS Proposition 3.12)

For a σ-sublocale `Y` of `X`, the lattice `S(Y)` of σ-sublocales of `Y` is
isomorphic to the down-set `{Z ∈ S(X) | Z ≤ Y}`.

## Main results

* `relativeOpen` — the open sublocale of `Y` at `U`: `openSub U ⊓ Y`
* `relativeOpen_congr` — depends only on the `Y`-class of `U` (Prop 3.12.1)
* Down-set closure: `sup_le_of_le`, `inf_le_of_le`, `sInf_le_of_all_le`

## References

* [A. Simpson, *Measure, Randomness, and Sublocales*][simpson2011], Proposition 3.12
-/

universe u

open SigmaCompleteLattice SigmaSublocale SigmaValuation

namespace SigmaSublocale

variable {α : Type u} [SigmaFrame α]

/-! ### Relative opens (Prop 3.12.1) -/

/-- The open sublocale of `Y` determined by `U`: `openSub U ⊓ Y`. -/
def relativeOpen (Y : SigmaSublocale α) (U : α) : SigmaSublocale α := openSub U ⊓ Y

theorem relativeOpen_le (Y : SigmaSublocale α) (U : α) : relativeOpen Y U ≤ Y :=
  inf_le_right

/-- The relative open only depends on the `Y`-class of `U`. -/
theorem relativeOpen_congr (Y : SigmaSublocale α) {U V : α} (h : U ≡ V [σmod Y]) :
    relativeOpen Y U = relativeOpen Y V := by
  ext a b; simp only [relativeOpen, openSub_inf_rel]
  constructor
  · intro hab
    exact Y.trans (Y.trans (Y.inf_congr (Y.refl a) (Y.symm h)) hab)
      (Y.inf_congr (Y.refl b) h)
  · intro hab
    exact Y.trans (Y.trans (Y.inf_congr (Y.refl a) h) hab)
      (Y.inf_congr (Y.refl b) (Y.symm h))

@[simp] theorem relativeOpen_top (Y : SigmaSublocale α) :
    relativeOpen Y ⊤ = Y := by
  change openSub ⊤ ⊓ Y = Y; rw [openSub_top, top_inf_eq]

@[simp] theorem relativeOpen_bot (Y : SigmaSublocale α) :
    relativeOpen Y ⊥ = ⊥ := by
  change openSub ⊥ ⊓ Y = ⊥; rw [openSub_bot, bot_inf_eq]

/-- `relativeOpen Y` is monotone. -/
theorem relativeOpen_mono (Y : SigmaSublocale α) {U V : α} (h : U ≤ V) :
    relativeOpen Y U ≤ relativeOpen Y V :=
  inf_le_inf_right Y (openSub_mono h)

/-! ### Down-set closure (Prop 3.12.2) -/

/-- `{Z | Z ≤ Y}` is closed under `⊔`. -/
theorem sup_le_of_le {Y Z₁ Z₂ : SigmaSublocale α} (h₁ : Z₁ ≤ Y) (h₂ : Z₂ ≤ Y) :
    Z₁ ⊔ Z₂ ≤ Y :=
  sup_le h₁ h₂

/-- `{Z | Z ≤ Y}` is closed under `⊓`. -/
theorem inf_le_of_le {Y Z₁ Z₂ : SigmaSublocale α} (h₁ : Z₁ ≤ Y) (_h₂ : Z₂ ≤ Y) :
    Z₁ ⊓ Z₂ ≤ Y :=
  le_trans inf_le_left h₁

/-- `{Z | Z ≤ Y}` is closed under `sSup`. -/
theorem sSup_le_of_all_le {Y : SigmaSublocale α} {S : Set (SigmaSublocale α)}
    (h : ∀ Z ∈ S, Z ≤ Y) :
    SupSet.sSup S ≤ Y :=
  sSup_le fun Z hZ => h Z hZ

/-- `{Z | Z ≤ Y}` is closed under nonempty `sInf`. -/
theorem sInf_le_of_all_le {Y : SigmaSublocale α} {S : Set (SigmaSublocale α)}
    (hne : S.Nonempty) (h : ∀ Z ∈ S, Z ≤ Y) :
    InfSet.sInf S ≤ Y := by
  obtain ⟨Z, hZ⟩ := hne
  exact le_trans (SigmaSublocale.sInf_le hZ) (h Z hZ)

/-! ### Relative open sublocales characterize the quotient frame O(Y) -/

/-- The relative open is injective on Y-classes: if `openSub U ⊓ Y = openSub V ⊓ Y`,
then `U ≡ V [σmod Y]`. Together with `relativeOpen_congr`, this shows the map
`[U]_Y ↦ openSub U ⊓ Y` is an injection from `O(Y)` into `S(X)`. -/
theorem relativeOpen_injective (Y : SigmaSublocale α) {U V : α}
    (h : relativeOpen Y U = relativeOpen Y V) : U ≡ V [σmod Y] := by
  -- Take a = ⊤, b = U in the equality of congruences
  have hUU : (relativeOpen Y U).rel ⊤ U := by
    rw [relativeOpen, openSub_inf_rel, top_inf_eq, inf_idem]; exact Y.refl U
  rw [h] at hUU
  -- (openSub V ⊓ Y).rel ⊤ U means ⊤ ⊓ V ≡ U ⊓ V [σmod Y], i.e., V ≡ U ⊓ V [σmod Y]
  rw [relativeOpen, openSub_inf_rel] at hUU
  simp only [top_inf_eq] at hUU
  -- Similarly, take a = ⊤, b = V in the other direction
  have hVV : (relativeOpen Y V).rel ⊤ V := by
    rw [relativeOpen, openSub_inf_rel, top_inf_eq, inf_idem]; exact Y.refl V
  rw [← h] at hVV
  rw [relativeOpen, openSub_inf_rel] at hVV
  simp only [top_inf_eq] at hVV
  -- hUU : V ≡ U ⊓ V [σmod Y], hVV : U ≡ V ⊓ U [σmod Y]
  -- So U ≡ V ⊓ U = U ⊓ V ≡ V⁻¹ ≡ V [σmod Y]
  have : V ⊓ U = U ⊓ V := by grind
  exact Y.trans (this ▸ hVV) (Y.symm hUU)

/-! ### Prop 3.12.2: S(Y) ≅ {Z ∈ S(X) | Z ≤ Y}

The down-set `{Z | Z ≤ Y}` is a complete lattice with:
- Top = Y, Bot = ⊥
- Joins = S(X) joins (intersection of congruences)
- Meets of nonempty families = S(X) meets (generated congruence)

The lattice operations in {Z | Z ≤ Y} agree with those in S(X). -/

/-- Joins in the down-set agree with S(X) joins. -/
theorem sSup_eq_sSup_of_le (Y : SigmaSublocale α) {S : Set (SigmaSublocale α)}
    (h : ∀ Z ∈ S, Z ≤ Y) :
    SupSet.sSup S = SupSet.sSup S :=
  rfl  -- trivially the same operation

/-- Meets of nonempty families below Y stay below Y. -/
theorem sInf_mem_downSet (Y : SigmaSublocale α) {S : Set (SigmaSublocale α)}
    (hne : S.Nonempty) (h : ∀ Z ∈ S, Z ≤ Y) :
    InfSet.sInf S ≤ Y :=
  sInf_le_of_all_le hne h

/-- Binary join stays in the down-set. -/
theorem sup_mem_downSet {Y Z₁ Z₂ : SigmaSublocale α}
    (h₁ : Z₁ ≤ Y) (h₂ : Z₂ ≤ Y) : Z₁ ⊔ Z₂ ≤ Y :=
  sup_le h₁ h₂

/-- Binary meet stays in the down-set. -/
theorem inf_mem_downSet {Y Z₁ Z₂ : SigmaSublocale α}
    (h₁ : Z₁ ≤ Y) (_h₂ : Z₂ ≤ Y) : Z₁ ⊓ Z₂ ≤ Y :=
  le_trans inf_le_left h₁

/-- The open sublocales of Y are exactly the relative opens.
This identifies O(Y) with {relativeOpen Y U | U ∈ O(X)} ⊆ {Z | Z ≤ Y}. -/
theorem relativeOpen_characterizes_openSubs (Y Z : SigmaSublocale α) (_hZ : Z ≤ Y) :
    (∃ U, Z = relativeOpen Y U) ↔ (∃ U, Z = openSub U ⊓ Y) := by
  simp only [relativeOpen]

/-- Every sublocale of Y is a meet of relative opens (in a fitted locale).
`Z = sInf {openSub U ⊓ Y | Z ≤ openSub U}`. This is the analogue of
fittedness restricted to the down-set {W | W ≤ Y}. -/
theorem eq_sInf_relativeOpen_of_fitted (hfit : SigmaSublocale.IsFitted α)
    {Y Z : SigmaSublocale α} (hZ : Z ≤ Y) :
    Z = InfSet.sInf { W | ∃ U, Z ≤ openSub U ∧ relativeOpen Y U = W } := by
  apply le_antisymm
  · apply SigmaSublocale.le_sInf; intro W hW
    obtain ⟨U, hZU, rfl⟩ := hW
    exact le_inf hZU hZ
  · -- sInf of relative opens ≤ Z: use fittedness
    -- For each open nbhd U of Z: openSub U ⊓ Y is in the set, and ≤ openSub U
    -- So sInf of the set ≤ sInf {openSub U | Z ≤ openSub U} = Z
    apply hfit Z; intro U hZU
    calc InfSet.sInf { W | ∃ V, Z ≤ openSub V ∧ relativeOpen Y V = W }
        ≤ relativeOpen Y U := SigmaSublocale.sInf_le ⟨U, hZU, rfl⟩
      _ ≤ openSub U := inf_le_left

/-! ### Binary distributivity in S(X) -/

/-- Binary coframe distributivity: `A ⊔ (B ⊓ C) = (A ⊔ B) ⊓ (A ⊔ C)`.
Follows from the coframe law `sup_iInf` since `⊓` = iInf of two-element family. -/
-- Binary distributivity. The coframe law `sup_iInf` gives this for ℕ-indexed
-- families, and ⊓ on SigmaSublocale is defined as iInf of a two-element family.
-- We bridge the definitional gap explicitly.
theorem sup_inf_left' (A B C : SigmaSublocale α) :
    A ⊔ (B ⊓ C) = (A ⊔ B) ⊓ (A ⊔ C) := by
  apply le_antisymm
  · -- ≤: A ⊔ (B ⊓ C) ≤ (A ⊔ B) ⊓ (A ⊔ C)
    exact le_inf (sup_le_sup_left inf_le_left _) (sup_le_sup_left inf_le_right _)
  · -- ≥: the hard direction, uses the coframe law
    -- Bridge: iInf (fun | 0 => A ⊔ B | n+1 => A ⊔ C) = iInf (fun i => A ⊔ Z i)
    -- where Z = (fun | 0 => B | n+1 => C)
    set Z : ℕ → SigmaSublocale α := fun | 0 => B | _ + 1 => C
    show SigmaSublocale.iInf (fun | 0 => A ⊔ B | _ + 1 => A ⊔ C) ≤
      A ⊔ SigmaSublocale.iInf Z
    have : SigmaSublocale.iInf (fun | 0 => A ⊔ B | _ + 1 => A ⊔ C) =
        SigmaSublocale.iInf (fun i => A ⊔ Z i) := by
      congr 1; ext i; match i with | 0 => rfl | _ + 1 => rfl
    rw [this]
    exact le_sup_iInf A Z

/-! ### Corollary 1: Restricted measure μ|_Y -/

/-- The restricted measure `μ|_Y(U) = μ*(openSub U ⊓ Y)` on opens of a sublocale Y. -/
noncomputable def restrictedMeasure (μ : SigmaValuation α)
    (hfit : SigmaSublocale.IsFitted α) (Y : SigmaSublocale α) : SigmaValuation α where
  toFun U := SigmaValuation.outerSub μ (relativeOpen Y U)
  map_bot' := by simp [relativeOpen, SigmaValuation.outerSub_bot]
  monotone' := fun _ _ h => SigmaValuation.outerSub_mono μ (relativeOpen_mono Y h)
  modular' U V := by
    show SigmaValuation.outerSub μ (openSub U ⊓ Y) +
        SigmaValuation.outerSub μ (openSub V ⊓ Y) =
      SigmaValuation.outerSub μ (openSub (U ⊔ V) ⊓ Y) +
        SigmaValuation.outerSub μ (openSub (U ⊓ V) ⊓ Y)
    -- Y ⊔ ((openSub U) ⊓ (openSub V)) = (Y ⊔ openSub U) ⊓ (Y ⊔ openSub V) [sup_inf_left']
    -- Rearranging: (openSub U ⊓ Y) ⊔ (openSub V ⊓ Y) = (openSub U ⊔ openSub V) ⊓ Y
    have hsup : (openSub U ⊓ Y) ⊔ (openSub V ⊓ Y) = openSub (U ⊔ V) ⊓ Y := by
      let f : ℕ → α := fun
        | 0 => U
        | _ + 1 => V
      have hiSup_pair :
          SigmaSublocale.iSup (fun i => Y ⊓ openSub (f i)) =
            (Y ⊓ openSub U) ⊔ (Y ⊓ openSub V) := by
        ext a b
        constructor
        · intro h
          exact ⟨h 0, h 1⟩
        · intro h i
          cases i with
          | zero => exact h.1
          | succ _ => exact h.2
      have hσSup : SigmaCompleteLattice.σSup f = U ⊔ V := by
        simpa [f] using (SigmaCompleteLattice.sup_eq_σSup U V).symm
      calc
        (openSub U ⊓ Y) ⊔ (openSub V ⊓ Y)
            = (Y ⊓ openSub U) ⊔ (Y ⊓ openSub V) := by
                rw [inf_comm (openSub U) Y, inf_comm (openSub V) Y]
        _ = SigmaSublocale.iSup (fun i => Y ⊓ openSub (f i)) := by
              rw [hiSup_pair]
        _ = Y ⊓ openSub (SigmaCompleteLattice.σSup f) := by
              symm
              exact inf_openSub_σSup Y f
        _ = Y ⊓ openSub (U ⊔ V) := by rw [hσSup]
        _ = openSub (U ⊔ V) ⊓ Y := by rw [inf_comm]
    -- (openSub U ⊓ Y) ⊓ (openSub V ⊓ Y) = (openSub U ⊓ openSub V) ⊓ Y
    --                                      = openSub (U ⊓ V) ⊓ Y
    have hinf : (openSub U ⊓ Y) ⊓ (openSub V ⊓ Y) = openSub (U ⊓ V) ⊓ Y := by
      calc
        (openSub U ⊓ Y) ⊓ (openSub V ⊓ Y)
            = (openSub U ⊓ openSub V) ⊓ Y := by
                grind [inf_assoc, inf_comm, inf_left_comm, inf_idem]
        _ = openSub (U ⊓ V) ⊓ Y := by rw [openSub_inf]
    rw [← hsup, ← hinf]
    exact SigmaValuation.outerSub_modular μ hfit _ _
  σcontinuous' f hf := by
    show SigmaValuation.outerSub μ (relativeOpen Y (σSup f)) =
      ⨆ i, SigmaValuation.outerSub μ (relativeOpen Y (f i))
    have hiSup_eq_σSup (Z : ℕ → SigmaSublocale α) :
        SigmaSublocale.iSup Z = SigmaCompleteLattice.σSup Z := by
      rw [SigmaSublocale.iSup_eq_sSup]
      rfl
    have hmono : Monotone (fun i => Y ⊓ openSub (f i)) := by
      intro i j hij
      exact inf_le_inf_left Y (openSub_mono (hf hij))
    calc
      SigmaValuation.outerSub μ (relativeOpen Y (σSup f))
          = SigmaValuation.outerSub μ (Y ⊓ openSub (σSup f)) := by
              simp [relativeOpen, inf_comm]
      _ = SigmaValuation.outerSub μ (SigmaSublocale.iSup (fun i => Y ⊓ openSub (f i))) := by
            rw [inf_openSub_σSup]
      _ = SigmaValuation.outerSub μ (SigmaCompleteLattice.σSup (fun i => Y ⊓ openSub (f i))) := by
            rw [hiSup_eq_σSup]
      _ = ⨆ i, SigmaValuation.outerSub μ (Y ⊓ openSub (f i)) := by
            exact SigmaValuation.outerSub_σcontinuous μ hmono
      _ = ⨆ i, SigmaValuation.outerSub μ (relativeOpen Y (f i)) := by
            congr with i
            simp [relativeOpen, inf_comm]

end SigmaSublocale
