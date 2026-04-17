/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.Reals
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Data.Rat.Cast.Order

/-!
# Spatialization: `𝔏(ℝ) →σ Opens ℝ`

The pointfree frame of reals `Reals` has a canonical σ-frame homomorphism into
the classical topology of `ℝ` — the opens of ℝ viewed as a (σ-)frame. Every
formal interval generator `gen p q : Reals` maps to the classical open interval
`Set.Ioo (↑p : ℝ) (↑q : ℝ)`.

This homomorphism is **not** an isomorphism: `Reals` is not spatial, so the
map has a non-trivial kernel. But it is the natural comparison map, and its
existence witnesses that `Reals` models the same locale-theoretic data as the
classical topology on ℝ.

## Main definitions

* `Reals.intervalOpens p q` — the classical open interval `(↑p, ↑q) : Opens ℝ`
* `Reals.toOpens : Reals →σ TopologicalSpace.Opens ℝ` — the canonical hom

## Main results

* `Reals.toOpens_gen` — `toOpens (gen p q) = intervalOpens p q`

## References

* Picado–Pultr, *Frames and Locales* §XIV.1 — 𝔏(ℝ) and comparison with classical
  topology.
-/

universe u

open TopologicalSpace

namespace Reals

/-- The classical open interval `(↑p, ↑q) ⊂ ℝ` as an element of `Opens ℝ`. -/
noncomputable def intervalOpens (p q : ℚ) : Opens ℝ :=
  ⟨Set.Ioo (p : ℝ) (q : ℝ), isOpen_Ioo⟩

@[simp] theorem intervalOpens_coe (p q : ℚ) :
    (intervalOpens p q : Set ℝ) = Set.Ioo (p : ℝ) (q : ℝ) := rfl

/-- The function on generators: `(p, q) ↦ (↑p, ↑q) : Opens ℝ`. -/
noncomputable def intervalOf : RealGen → Opens ℝ := fun pq => intervalOpens pq.1 pq.2

@[simp] theorem intervalOf_apply (p q : ℚ) : intervalOf (p, q) = intervalOpens p q := rfl

/-! ### R1: classical intersection -/

theorem intervalOpens_inf (p q r s : ℚ) :
    intervalOpens p q ⊓ intervalOpens r s = intervalOpens (max p r) (min q s) := by
  apply Opens.ext
  change (Set.Ioo (p : ℝ) (q : ℝ)) ∩ (Set.Ioo (r : ℝ) (s : ℝ)) =
    Set.Ioo ((max p r : ℚ) : ℝ) ((min q s : ℚ) : ℝ)
  rw [Set.Ioo_inter_Ioo, Rat.cast_max, Rat.cast_min]

/-! ### R2: overlap union -/

theorem intervalOpens_sup {p q r s : ℚ} (h₁ : p ≤ r) (h₂ : r < q) (h₃ : q ≤ s) :
    intervalOpens p q ⊔ intervalOpens r s = intervalOpens p s := by
  apply Opens.ext
  change (Set.Ioo (p : ℝ) (q : ℝ)) ∪ (Set.Ioo (r : ℝ) (s : ℝ)) = Set.Ioo (p : ℝ) (s : ℝ)
  have h₁ℝ : (p : ℝ) ≤ (r : ℝ) := Rat.cast_le.mpr h₁
  have h₂ℝ : (r : ℝ) < (q : ℝ) := Rat.cast_lt.mpr h₂
  have h₃ℝ : (q : ℝ) ≤ (s : ℝ) := Rat.cast_le.mpr h₃
  rw [Set.Ioo_union_Ioo' h₂ℝ (lt_of_le_of_lt h₁ℝ (h₂ℝ.trans_le h₃ℝ))]
  congr 1
  · exact min_eq_left h₁ℝ
  · exact max_eq_right h₃ℝ

/-! ### R3: interpolation via density of ℚ in ℝ -/

theorem intervalOpens_eq_σiSup_interp (p q : ℚ) :
    intervalOpens p q =
      SigmaCompleteLattice.σiSup (fun (b : RealGen) =>
        if p < b.1 ∧ b.1 < b.2 ∧ b.2 < q then intervalOpens b.1 b.2 else (⊥ : Opens ℝ)) := by
  apply Opens.ext
  -- σiSup on Opens reduces to ⨆ via decode; carrier is ⋃.
  apply Set.eq_of_subset_of_subset
  · -- ⊆: every x ∈ Ioo p q has rationals p < r < x < s < q with x ∈ Ioo r s
    intro x ⟨hpx, hxq⟩
    obtain ⟨r, hpr, hrx⟩ := exists_rat_btwn hpx
    obtain ⟨s, hxs, hsq⟩ := exists_rat_btwn hxq
    have hrs : r < s := by
      have : (r : ℝ) < (s : ℝ) := hrx.trans hxs
      exact_mod_cast this
    have hpR : p < r := by exact_mod_cast hpr
    have hsQ : s < q := by exact_mod_cast hsq
    -- x ∈ carrier of Opens indexed by (r, s)
    have hle := SigmaCompleteLattice.le_σiSup
      (fun (b : RealGen) =>
        if p < b.1 ∧ b.1 < b.2 ∧ b.2 < q then intervalOpens b.1 b.2 else (⊥ : Opens ℝ))
      (r, s)
    apply hle
    change x ∈ (if p < r ∧ r < s ∧ s < q then intervalOpens r s
      else (⊥ : Opens ℝ) : Opens ℝ).carrier
    rw [if_pos ⟨hpR, hrs, hsQ⟩]
    exact ⟨hrx, hxs⟩
  · -- ⊇: each term of the σiSup is ≤ intervalOpens p q
    intro x hx
    -- Unfold σiSup: x is in ⋃ n, (decode n).fold
    obtain ⟨n, hxn⟩ := (Opens.mem_iSup (α := ℝ)).mp hx
    -- hxn : x ∈ match decode n with | some b => if ... else ⊥ | none => ⊥
    rcases hEnc : Encodable.decode (α := RealGen) n with _ | b
    · simp [hEnc] at hxn
    · simp only [hEnc] at hxn
      by_cases hb : p < b.1 ∧ b.1 < b.2 ∧ b.2 < q
      · rw [if_pos hb] at hxn
        obtain ⟨hbx, hxb⟩ := hxn
        refine ⟨?_, ?_⟩
        · exact (Rat.cast_lt.mpr hb.1).trans hbx
        · exact hxb.trans (Rat.cast_lt.mpr hb.2.2)
      · rw [if_neg hb] at hxn
        exact absurd hxn (Set.notMem_empty _)

/-! ### R4: intervals exhaust ℝ -/

theorem univ_eq_σiSup_intervalOpens :
    (⊤ : Opens ℝ) = SigmaCompleteLattice.σiSup (fun (pq : RealGen) => intervalOpens pq.1 pq.2) := by
  apply Opens.ext
  apply Set.eq_of_subset_of_subset
  · intro x _
    obtain ⟨p, hpx⟩ := exists_rat_lt x
    obtain ⟨q, hxq⟩ := exists_rat_gt x
    have hle := SigmaCompleteLattice.le_σiSup
      (fun (pq : RealGen) => intervalOpens pq.1 pq.2) (p, q)
    apply hle
    exact ⟨hpx, hxq⟩
  · intro _ _
    trivial

/-! ### Assemble: `intervalOf` respects the four relations -/

/-- Helper: `FreeσFrame.lift intervalOf` applied to a generator is `intervalOpens`. -/
@[simp] theorem lift_intervalOf_unit (pq : RealGen) :
    FreeσFrame.lift intervalOf (FreeσFrame.unit pq) = intervalOpens pq.1 pq.2 := by
  rw [FreeσFrame.lift_unit]; rfl

theorem intervalOf_respects {x y : FreeσFrame RealGen} (h : Reals.relation x y) :
    FreeσFrame.lift intervalOf x = FreeσFrame.lift intervalOf y := by
  cases h with
  | R1 p q r s =>
    -- LHS : lift (unit (p,q) ⊓ unit (r,s)); RHS : lift (unit (max p r, min q s))
    rw [show formalInterval p q = FreeσFrame.unit (p, q) from rfl,
        show formalInterval r s = FreeσFrame.unit (r, s) from rfl,
        show formalInterval (max p r) (min q s) = FreeσFrame.unit (max p r, min q s) from rfl,
        SigmaFrameHom.map_inf, lift_intervalOf_unit, lift_intervalOf_unit,
        lift_intervalOf_unit]
    exact intervalOpens_inf p q r s
  | R2 p q r s h₁ h₂ h₃ =>
    rw [show formalInterval p q = FreeσFrame.unit (p, q) from rfl,
        show formalInterval r s = FreeσFrame.unit (r, s) from rfl,
        show formalInterval p s = FreeσFrame.unit (p, s) from rfl,
        SigmaFrameHom.map_sup, lift_intervalOf_unit, lift_intervalOf_unit,
        lift_intervalOf_unit]
    exact intervalOpens_sup h₁ h₂ h₃
  | R3 p q =>
    rw [show formalInterval p q = FreeσFrame.unit (p, q) from rfl,
        lift_intervalOf_unit, SigmaFrameHom.map_σiSup,
        intervalOpens_eq_σiSup_interp p q]
    congr 1
    funext b
    by_cases hb : p < b.1 ∧ b.1 < b.2 ∧ b.2 < q
    · rw [if_pos hb, if_pos hb, lift_intervalOf_unit]
    · rw [if_neg hb, if_neg hb, SigmaFrameHom.map_bot]
  | R4 =>
    rw [map_top, SigmaFrameHom.map_σiSup, univ_eq_σiSup_intervalOpens]
    congr 1
    funext pq
    rw [lift_intervalOf_unit]

/-! ### The canonical σ-frame hom -/

/-- The canonical σ-frame hom from the pointfree frame of reals to the classical
topology of `ℝ`. Sends each generator `(p, q)` to the open interval `(↑p, ↑q)`. -/
noncomputable def toOpens : Reals →σ Opens ℝ :=
  Reals.lift intervalOf intervalOf_respects

@[simp] theorem toOpens_gen (p q : ℚ) :
    toOpens (gen p q) = intervalOpens p q := by
  change Reals.lift intervalOf intervalOf_respects (gen p q) = _
  rw [Reals.lift_gen]
  rfl

/-! ### Corollary: iff-form of `gen_eq_bot` -/

/-- `intervalOpens p q = ⊥ ↔ q ≤ p` (empty interval iff endpoints reversed). -/
theorem intervalOpens_eq_bot_iff {p q : ℚ} :
    intervalOpens p q = (⊥ : Opens ℝ) ↔ q ≤ p := by
  rw [← Opens.coe_inj]
  change Set.Ioo ((p : ℚ) : ℝ) ((q : ℚ) : ℝ) = ∅ ↔ q ≤ p
  rw [Set.Ioo_eq_empty_iff]
  exact ⟨fun h => by exact_mod_cast not_lt.mp h,
         fun h => not_lt.mpr (by exact_mod_cast h)⟩

/-- Degenerate pairs are exactly `⊥`: `gen p q = ⊥` iff `q ≤ p`. The backward
direction is `gen_eq_bot_of_ge` (from R3). The forward direction uses that
`toOpens` sends `gen p q` to the non-empty open interval when `p < q`. -/
theorem gen_eq_bot_iff {p q : ℚ} : gen p q = (⊥ : Reals) ↔ q ≤ p := by
  refine ⟨fun h => ?_, gen_eq_bot_of_ge⟩
  have := congrArg toOpens h
  rw [toOpens_gen, SigmaFrameHom.map_bot] at this
  exact intervalOpens_eq_bot_iff.mp this

/-- Complete characterization of the generator order: `gen p' q' ≤ gen p q` iff
either `gen p' q'` is degenerate, or `(p', q')` is a sub-interval of `(p, q)`. -/
theorem gen_le_iff {p' q' p q : ℚ} :
    gen p' q' ≤ gen p q ↔ gen p' q' = (⊥ : Reals) ∨ (p ≤ p' ∧ q' ≤ q) := by
  constructor
  · intro hle
    by_cases hdeg : q' ≤ p'
    · exact Or.inl (gen_eq_bot_of_ge hdeg)
    · push_neg at hdeg
      right
      have hle_opens : toOpens (gen p' q') ≤ toOpens (gen p q) :=
        SigmaFrameHomClass.monotone toOpens hle
      rw [toOpens_gen, toOpens_gen] at hle_opens
      have hsub : Set.Ioo ((p' : ℚ) : ℝ) ((q' : ℚ) : ℝ) ⊆
          Set.Ioo ((p : ℚ) : ℝ) ((q : ℚ) : ℝ) := hle_opens
      have hp'q'ℝ : ((p' : ℚ) : ℝ) < ((q' : ℚ) : ℝ) := by exact_mod_cast hdeg
      rw [Set.Ioo_subset_Ioo_iff hp'q'ℝ] at hsub
      exact ⟨by exact_mod_cast hsub.1, by exact_mod_cast hsub.2⟩
  · rintro (hbot | ⟨hpp', hq'q⟩)
    · rw [hbot]; exact bot_le
    · exact gen_le_gen hpp' hq'q

/-! ### Surjectivity of `toOpens`

Every classical open in `ℝ` arises as `toOpens x` for some `x : Reals`.
Constructively: the σSup in `Reals` of the generators `gen p q` whose image
is contained in `U`. -/

/-- Explicit pre-image of `U : Opens ℝ` in `Reals`: the σ-sup of all rational
interval generators whose associated open is contained in `U`. -/
noncomputable def ofOpen (U : Opens ℝ) : Reals :=
  open Classical in
  SigmaCompleteLattice.σiSup (fun (pq : RealGen) =>
    if (Set.Ioo ((pq.1 : ℚ) : ℝ) ((pq.2 : ℚ) : ℝ) : Set ℝ) ⊆ (U : Set ℝ)
    then gen pq.1 pq.2 else (⊥ : Reals))

theorem toOpens_ofOpen (U : Opens ℝ) : toOpens (ofOpen U) = U := by
  classical
  apply Opens.ext
  rw [show toOpens (ofOpen U) =
    SigmaCompleteLattice.σiSup (fun (pq : RealGen) =>
      if (Set.Ioo ((pq.1 : ℚ) : ℝ) ((pq.2 : ℚ) : ℝ) : Set ℝ) ⊆ (U : Set ℝ)
      then intervalOpens pq.1 pq.2 else (⊥ : Opens ℝ)) from ?_]
  · -- Reduce to set-level equality
    apply Set.eq_of_subset_of_subset
    · -- σiSup body ⊆ U: each term is either ⊥ or ⊆ U by its guard
      intro x hx
      obtain ⟨n, hxn⟩ := (Opens.mem_iSup (α := ℝ)).mp hx
      rcases hEnc : Encodable.decode (α := RealGen) n with _ | pq
      · simp [hEnc] at hxn
      · simp only [hEnc] at hxn
        by_cases hsub : (Set.Ioo ((pq.1 : ℚ) : ℝ) ((pq.2 : ℚ) : ℝ) : Set ℝ)
            ⊆ (U : Set ℝ)
        · rw [if_pos hsub] at hxn
          exact hsub hxn
        · rw [if_neg hsub] at hxn
          exact absurd hxn (Set.notMem_empty _)
    · -- U ⊆ σiSup body: basis property gives a rational interval at each x ∈ U
      intro x hxU
      have hbasis := Real.isTopologicalBasis_Ioo_rat.isOpen_iff.mp U.isOpen x hxU
      obtain ⟨t, ht_basis, hxt, htU⟩ := hbasis
      simp only [Set.mem_iUnion] at ht_basis
      obtain ⟨p, q, _hpq, htEq⟩ := ht_basis
      simp only [Set.mem_singleton_iff] at htEq
      subst htEq
      -- At index (p, q) the σiSup body is `intervalOpens p q` (guard satisfied).
      have hle := SigmaCompleteLattice.le_σiSup
        (fun (pq : RealGen) =>
          if (Set.Ioo ((pq.1 : ℚ) : ℝ) ((pq.2 : ℚ) : ℝ) : Set ℝ) ⊆ (U : Set ℝ)
          then intervalOpens pq.1 pq.2 else (⊥ : Opens ℝ)) (p, q)
      apply hle
      change x ∈ (if (Set.Ioo ((p : ℚ) : ℝ) ((q : ℚ) : ℝ) : Set ℝ) ⊆ (U : Set ℝ)
        then intervalOpens p q else (⊥ : Opens ℝ) : Opens ℝ).carrier
      rw [if_pos htU]
      exact hxt
  · -- toOpens (σiSup (if ... then gen else ⊥)) = σiSup (if ... then intervalOpens else ⊥)
    rw [ofOpen, SigmaFrameHom.map_σiSup]
    congr 1
    funext pq
    by_cases h : (Set.Ioo ((pq.1 : ℚ) : ℝ) ((pq.2 : ℚ) : ℝ) : Set ℝ) ⊆ (U : Set ℝ)
    · rw [if_pos h, if_pos h, toOpens_gen]
    · rw [if_neg h, if_neg h, SigmaFrameHom.map_bot]

theorem toOpens_surjective : Function.Surjective toOpens :=
  fun U => ⟨ofOpen U, toOpens_ofOpen U⟩

end Reals
