/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.Reals.ToOpens
import LocaleLean.Reals.Point
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Classical spatiality of 𝔏(ℝ)

The σ-frame hom `toOpens : Reals →σ Opens ℝ` is classically an isomorphism.
Combined with `toOpens_surjective` (which we have), proving **injectivity** of
`toOpens` gives `Reals ≃ Opens ℝ` as σ-frames, and transporting the `Frame`
structure from `Opens ℝ` makes `Reals` an `Order.Frame`.

The core is a compactness argument: given `Ioo p q ⊆ toOpens a` as sets in `ℝ`,
for any strict interpolant `[r, s] ⊂⊂ (p, q)` the compact `[r, s]` is covered
by finitely many `Ioo pq'` with `gen pq' ≤ a`, and a chain-gluing via R2
produces `gen r s ≤ σSup of those gens ≤ a`. Apply R3 on `gen p q` to conclude.

**This uses classical Heine–Borel**, unlike most of our `Reals` development
(which goes through constructively modulo `Classical.choice` from `Quotient.out`).
Spatiality is equivalent to LPO in the constructive metatheory (Banaschewski),
so full classical logic is genuinely needed here.

## Main results

* `gen_le_of_intervalOpens_subset` — `Ioo pq ⊆ toOpens a → gen pq ≤ a`.
* `toOpens_injective` — `toOpens` is injective.
* `realsEquivOpens` — `Reals ≃ Opens ℝ` as an `OrderIso`.
* Transported `Order.Frame Reals` instance.
-/

universe u

namespace Reals

open scoped Classical

/-! ### Chain lemma: finite cover of `[r,s]` gives `gen r s ≤ sup of gens` -/

/-- If a Finset of open rational intervals covers `[r, s]` (as a set in `ℝ`),
then the σ-sup (in `Reals`) of their generators is ≥ `gen r s`.

Proof: strong induction on `F.card`. At the inductive step, pick any `pq₀ ∈ F`
containing `r`. If `pq₀.2 > s`, done via `gen_le_gen`. Else, find `pq_k ∈ F`
with `pq_k.1 < pq₀.2 < pq_k.2` (using the cover at `pq₀.2`). Pick a rational
`r'` in `(max pq₀.1 pq_k.1, pq₀.2)`. The set `F \ {pq₀}` still covers `[r', s]`
(points near `r'` are in `Ioo pq_k`; points past `pq_k.2` are in F minus both).
Apply IH to get `gen r' s ≤ (F \ {pq₀}).sup`. Combine with `gen pq₀` via R2
(`gen_sup_gen` with `pq₀.1 ≤ r' < pq₀.2 ≤ s`) to get `gen (pq₀.1, s) ≤ F.sup`,
and `gen r s ≤ gen (pq₀.1, s)` via `gen_le_gen`. -/
theorem gen_le_finset_sup_of_cover :
    ∀ (F : Finset RealGen) (r s : ℚ),
      Set.Icc (r : ℝ) (s : ℝ) ⊆
        ⋃ pq ∈ F, Set.Ioo ((pq.1 : ℚ) : ℝ) ((pq.2 : ℚ) : ℝ) →
      gen r s ≤ F.sup (fun pq : RealGen => gen pq.1 pq.2) := by
  intro F
  induction F using Finset.strongInduction with
  | _ F ih =>
    intro r s hcov
    -- Trivial cases
    by_cases hrs : r < s
    swap
    · push_neg at hrs
      exact (gen_eq_bot_of_ge hrs) ▸ bot_le
    have hrs_le : (r : ℝ) ≤ (s : ℝ) := by exact_mod_cast hrs.le
    -- r is in the cover, find pq₀
    have hr_in_Icc : (r : ℝ) ∈ Set.Icc (r : ℝ) (s : ℝ) := ⟨le_refl _, hrs_le⟩
    obtain ⟨pq₀, hpq₀_mem, hpq₀_cov⟩ := Set.mem_iUnion₂.mp (hcov hr_in_Icc)
    have hpq₀1_lt_r : ((pq₀.1 : ℚ) : ℝ) < (r : ℝ) := hpq₀_cov.1
    have hr_lt_pq₀2 : (r : ℝ) < ((pq₀.2 : ℚ) : ℝ) := hpq₀_cov.2
    -- Case: pq₀.2 > s → gen r s ≤ gen pq₀ ≤ F.sup
    by_cases hpq₀2_gt_s : (s : ℝ) < ((pq₀.2 : ℚ) : ℝ)
    · have hpq₀1_lt_r_q : pq₀.1 < r := by exact_mod_cast hpq₀1_lt_r
      have hs_lt_pq₀2_q : s < pq₀.2 := by exact_mod_cast hpq₀2_gt_s
      calc gen r s
          ≤ gen pq₀.1 pq₀.2 := gen_le_gen hpq₀1_lt_r_q.le hs_lt_pq₀2_q.le
        _ ≤ F.sup _ := Finset.le_sup hpq₀_mem
    -- Case: pq₀.2 ≤ s. Extend.
    push_neg at hpq₀2_gt_s
    have hpq₀2_le_s : ((pq₀.2 : ℚ) : ℝ) ≤ (s : ℝ) := hpq₀2_gt_s
    -- pq₀.2 ∈ [r, s], find pq_k covering it
    have hpq₀2_in_Icc : ((pq₀.2 : ℚ) : ℝ) ∈ Set.Icc (r : ℝ) (s : ℝ) :=
      ⟨hr_lt_pq₀2.le, hpq₀2_le_s⟩
    obtain ⟨pq_k, hpq_k_mem, hpq_k_cov⟩ := Set.mem_iUnion₂.mp (hcov hpq₀2_in_Icc)
    have hpq_k1_lt : ((pq_k.1 : ℚ) : ℝ) < ((pq₀.2 : ℚ) : ℝ) := hpq_k_cov.1
    have hpq_k2_gt : ((pq₀.2 : ℚ) : ℝ) < ((pq_k.2 : ℚ) : ℝ) := hpq_k_cov.2
    have hpq_k1_lt_q : pq_k.1 < pq₀.2 := by exact_mod_cast hpq_k1_lt
    have hpq_k2_gt_q : pq₀.2 < pq_k.2 := by exact_mod_cast hpq_k2_gt
    -- pq_k ≠ pq₀: else pq₀.2 < pq₀.2
    have hpq_k_ne : pq_k ≠ pq₀ := by
      intro heq
      rw [heq] at hpq_k2_gt_q
      exact lt_irrefl _ hpq_k2_gt_q
    -- pq_k ∈ F \ {pq₀}
    have hpq_k_in_F' : pq_k ∈ F.erase pq₀ := Finset.mem_erase.mpr ⟨hpq_k_ne, hpq_k_mem⟩
    -- Find rational r' in (max (max pq₀.1 pq_k.1) r, pq₀.2). We need r < r' so
    -- that [r', s] ⊆ [r, s].
    have hr_lt_pq₀2_q : r < pq₀.2 := by exact_mod_cast hr_lt_pq₀2
    have hp01_lt_p02 : pq₀.1 < pq₀.2 := by exact_mod_cast hpq₀1_lt_r.trans hr_lt_pq₀2
    have hM_lt : (max (max pq₀.1 pq_k.1) r : ℚ) < pq₀.2 := by
      apply max_lt
      · exact max_lt hp01_lt_p02 hpq_k1_lt_q
      · exact hr_lt_pq₀2_q
    have hM_lt_ℝ : ((max (max pq₀.1 pq_k.1) r : ℚ) : ℝ) < ((pq₀.2 : ℚ) : ℝ) :=
      by exact_mod_cast hM_lt
    obtain ⟨r', hr'_gt_max, hr'_lt_pq₀2⟩ := exists_rat_btwn hM_lt_ℝ
    have hr'_lt_pq₀2_q : r' < pq₀.2 := by exact_mod_cast hr'_lt_pq₀2
    have hpq₀1_lt_r'_q : pq₀.1 < r' := by
      have h1 : (pq₀.1 : ℝ) ≤ ((max (max pq₀.1 pq_k.1) r : ℚ) : ℝ) := by
        push_cast
        exact (le_max_left _ _).trans (le_max_left _ _)
      exact_mod_cast h1.trans_lt hr'_gt_max
    have hpq_k1_lt_r'_q : pq_k.1 < r' := by
      have h1 : (pq_k.1 : ℝ) ≤ ((max (max pq₀.1 pq_k.1) r : ℚ) : ℝ) := by
        push_cast
        exact (le_max_right _ _).trans (le_max_left _ _)
      exact_mod_cast h1.trans_lt hr'_gt_max
    have hr_lt_r'_q : r < r' := by
      have h1 : (r : ℝ) ≤ ((max (max pq₀.1 pq_k.1) r : ℚ) : ℝ) := by
        push_cast; exact le_max_right _ _
      exact_mod_cast h1.trans_lt hr'_gt_max
    -- F.erase pq₀ covers [r', s]
    have hcov' : Set.Icc (r' : ℝ) (s : ℝ) ⊆
        ⋃ pq ∈ F.erase pq₀, Set.Ioo ((pq.1 : ℚ) : ℝ) ((pq.2 : ℚ) : ℝ) := by
      intro x hx
      -- x ∈ [r', s]. Cases: x < pq_k.2 or x ≥ pq_k.2.
      by_cases hx_lt_k2 : x < ((pq_k.2 : ℚ) : ℝ)
      · -- x < pq_k.2 and x ≥ r' > pq_k.1, so x ∈ Ioo pq_k
        have hpq_k1_lt_x : ((pq_k.1 : ℚ) : ℝ) < x := by
          have hr' : ((pq_k.1 : ℚ) : ℝ) < (r' : ℝ) := by exact_mod_cast hpq_k1_lt_r'_q
          exact hr'.trans_le hx.1
        refine Set.mem_iUnion₂.mpr ⟨pq_k, hpq_k_in_F', ?_⟩
        exact ⟨hpq_k1_lt_x, hx_lt_k2⟩
      · -- x ≥ pq_k.2. x ∈ [r, s] (since r < r' ≤ x).
        push_neg at hx_lt_k2
        have hr_le_r'_ℝ : (r : ℝ) ≤ (r' : ℝ) := by exact_mod_cast hr_lt_r'_q.le
        have hx_in_rs : x ∈ Set.Icc (r : ℝ) (s : ℝ) := ⟨hr_le_r'_ℝ.trans hx.1, hx.2⟩
        obtain ⟨pq', hpq'_mem, hpq'_cov⟩ := Set.mem_iUnion₂.mp (hcov hx_in_rs)
        -- pq' ≠ pq₀: if x ∈ Ioo pq₀, then x < pq₀.2 < pq_k.2, but x ≥ pq_k.2.
        have hpq'_ne_pq₀ : pq' ≠ pq₀ := by
          intro heq
          rw [heq] at hpq'_cov
          -- hpq'_cov : x ∈ Ioo pq₀, so x < pq₀.2 < pq_k.2, but x ≥ pq_k.2. Contradiction.
          have : x < ((pq₀.2 : ℚ) : ℝ) := hpq'_cov.2
          have : x < ((pq_k.2 : ℚ) : ℝ) := this.trans hpq_k2_gt
          exact absurd this (not_lt.mpr hx_lt_k2)
        exact Set.mem_iUnion₂.mpr ⟨pq', Finset.mem_erase.mpr ⟨hpq'_ne_pq₀, hpq'_mem⟩, hpq'_cov⟩
    -- Apply IH to F.erase pq₀, which is a strict subset of F.
    have hF'_sub : F.erase pq₀ ⊂ F := Finset.erase_ssubset hpq₀_mem
    have hind : gen r' s ≤ (F.erase pq₀).sup (fun pq : RealGen => gen pq.1 pq.2) :=
      ih _ hF'_sub r' s hcov'
    -- Combine: gen pq₀ ⊔ gen r' s = gen pq₀.1 s via R2 (overlap).
    -- Conditions: pq₀.1 ≤ r' < pq₀.2 ≤ s ✓ (all established).
    have hr'_lt_s : r' < s := by
      have : r' < pq₀.2 := hr'_lt_pq₀2_q
      have : ((r' : ℚ) : ℝ) < ((pq₀.2 : ℚ) : ℝ) := by exact_mod_cast this
      have hp02_le_s_q : pq₀.2 ≤ s := by exact_mod_cast hpq₀2_le_s
      exact hr'_lt_pq₀2_q.trans_le hp02_le_s_q
    have hpq₀2_le_s_q : pq₀.2 ≤ s := by exact_mod_cast hpq₀2_le_s
    have hR2 : gen pq₀.1 pq₀.2 ⊔ gen r' s = gen pq₀.1 s :=
      gen_sup_gen hpq₀1_lt_r'_q.le hr'_lt_pq₀2_q hpq₀2_le_s_q
    -- gen r s ≤ gen pq₀.1 s
    have hgen_le : gen r s ≤ gen pq₀.1 s := by
      apply gen_le_gen
      · have : (pq₀.1 : ℝ) < (r : ℝ) := hpq₀1_lt_r
        exact_mod_cast this.le
      · exact le_refl _
    calc gen r s
        ≤ gen pq₀.1 s := hgen_le
      _ = gen pq₀.1 pq₀.2 ⊔ gen r' s := hR2.symm
      _ ≤ gen pq₀.1 pq₀.2 ⊔ (F.erase pq₀).sup (fun pq => gen pq.1 pq.2) :=
          sup_le_sup_left hind _
      _ ≤ F.sup (fun pq => gen pq.1 pq.2) := by
          apply sup_le
          · exact Finset.le_sup hpq₀_mem
          · exact Finset.sup_mono (Finset.erase_subset _ _)

/-! ### Cover reflection: `Ioo pq ⊆ toOpens a → gen pq ≤ a` -/

/-- The carrier of `toOpens a` is the union of `Ioo pq'` for `pq'` with
`gen pq' ≤ a`. Derived from the strong basis decomposition. -/
lemma toOpens_coe_eq (a : Reals) :
    (toOpens a : Set ℝ) =
      ⋃ (pq : RealGen) (_ : gen pq.1 pq.2 ≤ a),
        Set.Ioo ((pq.1 : ℚ) : ℝ) ((pq.2 : ℚ) : ℝ) := by
  ext x
  constructor
  · intro hx
    rw [← pointOfReal_mem_iff] at hx
    rw [eq_σiSup_gen_le a, SigmaFrameHom.map_σiSup, Point.σiSup_prop_iff] at hx
    obtain ⟨pq, hpq⟩ := hx
    by_cases hle : gen pq.1 pq.2 ≤ a
    · rw [if_pos hle] at hpq
      have hmem : (pq.1 : ℝ) < x ∧ x < (pq.2 : ℝ) := by
        have : pointOfReal x (gen pq.1 pq.2) := hpq
        rwa [pointOfReal_gen] at this
      exact Set.mem_iUnion₂.mpr ⟨pq, hle, hmem⟩
    · rw [if_neg hle, SigmaFrameHom.map_bot] at hpq
      exact hpq.elim
  · intro hx
    obtain ⟨pq, hle, hmem⟩ := Set.mem_iUnion₂.mp hx
    have : (intervalOpens pq.1 pq.2 : Set ℝ) ⊆ (toOpens a : Set ℝ) := by
      have h := SigmaFrameHomClass.monotone toOpens hle
      rw [toOpens_gen] at h
      exact h
    exact this hmem

/-- **Cover reflection**: if `Ioo p q ⊆ toOpens a` as sets in `ℝ`, then
`gen p q ≤ a` in `Reals`. The classical spatiality step.

Proof: apply R3 to reduce to strict interpolants `gen r s` with `p < r < s < q`.
`[r, s]` is compact and contained in `(p, q) ⊆ toOpens a`. By Heine–Borel, a
finite sub-family of `{Ioo pq' | gen pq' ≤ a}` covers `[r, s]`, and the chain
lemma gives `gen r s ≤ σSup of those gens ≤ a`. -/
theorem gen_le_of_intervalOpens_subset {p q : ℚ} {a : Reals}
    (h : (intervalOpens p q : Set ℝ) ⊆ (toOpens a : Set ℝ)) : gen p q ≤ a := by
  classical
  rw [gen_eq_σiSup_interp p q]
  apply SigmaCompleteLattice.σiSup_le
  intro b
  by_cases hb : p < b.1 ∧ b.1 < b.2 ∧ b.2 < q
  swap
  · rw [if_neg hb]; exact bot_le
  rw [if_pos hb]
  obtain ⟨hpb1, hb1b2, hb2q⟩ := hb
  -- [b.1, b.2] ⊂ Ioo p q
  have hsub : Set.Icc ((b.1 : ℚ) : ℝ) ((b.2 : ℚ) : ℝ) ⊆
      (intervalOpens p q : Set ℝ) := by
    intro x ⟨hxl, hxr⟩
    refine ⟨?_, ?_⟩
    · exact (by exact_mod_cast hpb1 : ((p : ℚ) : ℝ) < ((b.1 : ℚ) : ℝ)).trans_le hxl
    · exact hxr.trans_lt (by exact_mod_cast hb2q : ((b.2 : ℚ) : ℝ) < ((q : ℚ) : ℝ))
  have hsub_a : Set.Icc ((b.1 : ℚ) : ℝ) ((b.2 : ℚ) : ℝ) ⊆ (toOpens a : Set ℝ) :=
    hsub.trans h
  rw [toOpens_coe_eq] at hsub_a
  -- Compactness: finite subcover
  have hopen : ∀ pq ∈ {pq : RealGen | gen pq.1 pq.2 ≤ a},
      IsOpen (Set.Ioo ((pq.1 : ℚ) : ℝ) ((pq.2 : ℚ) : ℝ)) :=
    fun _ _ => isOpen_Ioo
  obtain ⟨b', hb'_sub, hb'_fin, hb'_cov⟩ :=
    isCompact_Icc.elim_finite_subcover_image hopen hsub_a
  -- Convert b' to a Finset
  let F : Finset RealGen := hb'_fin.toFinset
  have hF_cov : Set.Icc ((b.1 : ℚ) : ℝ) ((b.2 : ℚ) : ℝ) ⊆
      ⋃ pq ∈ F, Set.Ioo ((pq.1 : ℚ) : ℝ) ((pq.2 : ℚ) : ℝ) := by
    intro x hx
    obtain ⟨pq, hpq_mem, hpq_cov⟩ := Set.mem_iUnion₂.mp (hb'_cov hx)
    refine Set.mem_iUnion₂.mpr ⟨pq, ?_, hpq_cov⟩
    exact hb'_fin.mem_toFinset.mpr hpq_mem
  -- Chain lemma
  have hchain := gen_le_finset_sup_of_cover F b.1 b.2 hF_cov
  -- F.sup ≤ a since each pq ∈ F has gen pq ≤ a
  have hFsup : F.sup (fun pq : RealGen => gen pq.1 pq.2) ≤ a := by
    apply Finset.sup_le
    intro pq hpq
    have hpq_in : pq ∈ b' := hb'_fin.mem_toFinset.mp hpq
    exact hb'_sub hpq_in
  change gen b.1 b.2 ≤ a
  exact hchain.trans hFsup

/-! ### Spatiality: `toOpens` is injective; `Reals ≃ Opens ℝ`. -/

/-- **Classical spatiality**: `toOpens` is injective. Combined with
`toOpens_surjective`, this makes `toOpens` a σ-frame isomorphism. -/
theorem toOpens_injective : Function.Injective toOpens := by
  classical
  intro a b hab
  -- Show a ≤ b and b ≤ a.
  suffices h : ∀ (x y : Reals), toOpens x = toOpens y → x ≤ y by
    exact le_antisymm (h a b hab) (h b a hab.symm)
  intro x y hxy
  rw [eq_σiSup_gen_le x]
  apply SigmaCompleteLattice.σiSup_le
  intro pq
  by_cases hle : gen pq.1 pq.2 ≤ x
  · rw [if_pos hle]
    -- gen pq ≤ x → intervalOpens pq ≤ toOpens x = toOpens y → gen pq ≤ y
    have h1 : (intervalOpens pq.1 pq.2 : Set ℝ) ⊆ (toOpens y : Set ℝ) := by
      have := SigmaFrameHomClass.monotone toOpens hle
      rw [toOpens_gen, hxy] at this
      exact this
    exact gen_le_of_intervalOpens_subset h1
  · rw [if_neg hle]; exact bot_le

/-- The σ-frame isomorphism `Reals ≃ Opens ℝ`. -/
noncomputable def realsEquivOpens : Reals ≃o TopologicalSpace.Opens ℝ where
  toFun := toOpens
  invFun := ofOpen
  left_inv a := toOpens_injective (toOpens_ofOpen (toOpens a))
  right_inv U := toOpens_ofOpen U
  map_rel_iff' := by
    intro a b
    constructor
    · intro h
      -- toOpens a ≤ toOpens b → a ≤ b
      -- Apply injectivity-style argument
      rw [eq_σiSup_gen_le a]
      apply SigmaCompleteLattice.σiSup_le
      intro pq
      by_cases hle : gen pq.1 pq.2 ≤ a
      · rw [if_pos hle]
        have h1 : (intervalOpens pq.1 pq.2 : Set ℝ) ⊆ (toOpens b : Set ℝ) := by
          have := SigmaFrameHomClass.monotone toOpens hle
          rw [toOpens_gen] at this
          exact this.trans h
        exact gen_le_of_intervalOpens_subset h1
      · rw [if_neg hle]; exact bot_le
    · exact fun h => SigmaFrameHomClass.monotone toOpens h

@[simp] theorem realsEquivOpens_apply (a : Reals) : realsEquivOpens a = toOpens a := rfl
@[simp] theorem realsEquivOpens_symm_apply (U : TopologicalSpace.Opens ℝ) :
    realsEquivOpens.symm U = ofOpen U := rfl

/-! ### Frame structure on `Reals` via transport

Since `Reals ≃o TopologicalSpace.Opens ℝ` and `Opens ℝ` is an `Order.Frame`,
we transport the frame structure. This gives `Reals` arbitrary suprema and
infima (not just countable ones), and the frame distributive law. -/

noncomputable instance : SupSet Reals where
  sSup S := realsEquivOpens.symm (sSup (realsEquivOpens '' S))

noncomputable instance : InfSet Reals where
  sInf S := realsEquivOpens.symm (sInf (realsEquivOpens '' S))

theorem sSup_def (S : Set Reals) :
    sSup S = realsEquivOpens.symm (sSup (realsEquivOpens '' S)) := rfl

theorem sInf_def (S : Set Reals) :
    sInf S = realsEquivOpens.symm (sInf (realsEquivOpens '' S)) := rfl

theorem toOpens_sSup (S : Set Reals) : toOpens (sSup S) = sSup (toOpens '' S) := by
  change realsEquivOpens (realsEquivOpens.symm _) = _
  rw [realsEquivOpens.apply_symm_apply]
  rfl

theorem toOpens_sInf (S : Set Reals) : toOpens (sInf S) = sInf (toOpens '' S) := by
  change realsEquivOpens (realsEquivOpens.symm _) = _
  rw [realsEquivOpens.apply_symm_apply]
  rfl

noncomputable instance : CompleteLattice Reals :=
  { (inferInstance : Lattice Reals), (inferInstance : BoundedOrder Reals),
    (inferInstance : SupSet Reals), (inferInstance : InfSet Reals) with
    isLUB_sSup := fun S => by
      constructor
      · intro a ha
        change a ≤ realsEquivOpens.symm _
        rw [← realsEquivOpens.le_iff_le, realsEquivOpens.apply_symm_apply]
        exact le_sSup (Set.mem_image_of_mem _ ha)
      · intro a h
        change realsEquivOpens.symm _ ≤ a
        rw [← realsEquivOpens.le_iff_le, realsEquivOpens.apply_symm_apply]
        apply sSup_le
        rintro _ ⟨b, hb, rfl⟩
        exact realsEquivOpens.le_iff_le.mpr (h hb)
    isGLB_sInf := fun S => by
      constructor
      · intro a ha
        change realsEquivOpens.symm _ ≤ a
        rw [← realsEquivOpens.le_iff_le, realsEquivOpens.apply_symm_apply]
        exact sInf_le (Set.mem_image_of_mem _ ha)
      · intro a h
        change a ≤ realsEquivOpens.symm _
        rw [← realsEquivOpens.le_iff_le, realsEquivOpens.apply_symm_apply]
        apply le_sInf
        rintro _ ⟨b, hb, rfl⟩
        exact realsEquivOpens.le_iff_le.mpr (h hb) }


/-- Minimal axioms for building the Frame instance. -/
noncomputable def frameMinimalAxioms : Order.Frame.MinimalAxioms Reals where
  __ := (inferInstance : CompleteLattice Reals)
  inf_sSup_le_iSup_inf a S := by
    rw [← realsEquivOpens.le_iff_le]
    change toOpens (a ⊓ sSup S) ≤ _
    rw [SigmaFrameHom.map_inf, toOpens_sSup, inf_sSup_eq]
    apply iSup_le
    intro U
    apply iSup_le
    rintro ⟨b, hb, rfl⟩
    rw [← SigmaFrameHom.map_inf]
    have hle : a ⊓ b ≤ ⨆ b ∈ S, a ⊓ b := le_iSup₂ (f := fun x _ => a ⊓ x) b hb
    exact SigmaFrameHomClass.monotone toOpens hle

noncomputable instance : Order.Frame Reals := Order.Frame.ofMinimalAxioms frameMinimalAxioms

end Reals
