/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ExtendibleBand
import LocaleLean.Integration.LayerPrices

/-! # The greatest sublaw admitting cocontinuous extension

Remove the parts carried by finite unions of jump regions. The
resulting filtered meet gives the projection, with an explicit
formula on every region. With the countable chain condition, all
rare regions may be used in the formula.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
variable {X : Type*} [SigmaFrame X]
  {μ ν ρ τ : FiniteLaw X} {A B : SigmaSublocale X}
open Order

theorem le_outside : ν ≤ μ.outside A ↔ ν ≤ μ ∧ ν.price A = 0 := by
  constructor
  · intro l
    exact ⟨l.trans (μ.outside_le _),bot_unique
      ((le_iff_prices.mp l _).trans_eq (μ.price_outside _))⟩
  rintro ⟨l,z⟩
  obtain ⟨ρ,rfl⟩ := le_iff_exists.mp l
  apply le_iff_prices.mpr
  intro B
  apply (ENNReal.add_le_add_iff_left (((ν + ρ).part A).price_ne_top B)).mp
  rw [← price_add _ ((ν + ρ).outside A),part_outside,price_part,price_add,price_add]
  have k : ν.price (A ⊓ B) = 0 := bot_unique ((ν.price_mono inf_le_left).trans_eq z)
  rw [k,zero_add,add_comm (ρ.price _)]
  exact add_le_add_right (ρ.price_mono inf_le_right) _

theorem outside_anti (μ : FiniteLaw X) : Antitone μ.outside := by
  intro A B l
  exact le_outside.mpr ⟨μ.outside_le _,bot_unique
    (((μ.outside B).price_mono l).trans_eq (μ.price_outside B))⟩

theorem avoid_regions (P : SigmaSublocale X → Prop) (b : P ⊥)
    (join : ∀ A B, P A → P B → P (A ⊔ B)) (μ : FiniteLaw X) :
    ∃ ν, IsGreatest {ν : FiniteLaw X | ν ≤ μ ∧ ∀ A, P A → ν.price A = 0} ν ∧
      ∀ A, ν.price A = μ.price A - ⨆ R : Subtype P, μ.price (R.val ⊓ A) := by
  let z : Subtype P := ⟨⊥,b⟩
  have : Nonempty (Subtype P) := ⟨z⟩
  let f := fun R : Subtype P => μ.outside R.val
  have d : Directed (· ≥ ·) f := fun u v =>
    ⟨⟨_,join _ _ u.property v.property⟩,μ.outside_anti le_sup_left,μ.outside_anti le_sup_right⟩
  refine ⟨filtered f d,⟨⟨(filtered_le d z).trans (μ.outside_le _),
    fun A m => (le_outside.mp (filtered_le d ⟨A,m⟩)).2⟩,fun ν k =>
      le_filtered d fun u => le_outside.mpr ⟨k.1,k.2 _ u.property⟩⟩,fun A => ?_⟩
  rw [price_filtered d,ENNReal.sub_iSup (μ.price_ne_top A)]
  exact iInf_congr fun R => by simp only [f,outside,price_sub,price_part]

inductive FiniteDefect : SigmaSublocale X → Prop where
  | bot : FiniteDefect ⊥
  | overlap {A : SigmaSublocale X} (k : IsOverlap A) : FiniteDefect A
  | sup {A B : SigmaSublocale X} (a : FiniteDefect A) (b : FiniteDefect B) : FiniteDefect (A ⊔ B)

theorem finiteDefect_iff :
    μ.BooleanContinuity ↔ ∀ A, FiniteDefect A → μ.price A = 0 := by
  constructor
  · intro h A k
    induction k with
    | bot => exact μ.price_bot
    | overlap t => exact t.zero h
    | sup _ _ u v =>
      exact bot_unique (le_self_add.trans_eq ((μ.price_modular _ _).symm.trans
        (by rw [u,v,zero_add]; rfl)))
  intro k
  exact μ.boolean_iff_overlap.mpr fun _ _ m _ e => k _ (.overlap ⟨_,_,m,e,rfl⟩)

theorem extension_projection (μ : FiniteLaw X) :
    ∃ ν, IsGreatest {ν : FiniteLaw X | ν ≤ μ ∧ ν.BooleanContinuity} ν ∧
      ∀ A, ν.price A = μ.price A - ⨆ R : {R : SigmaSublocale X // FiniteDefect R},
        μ.price (R.val ⊓ A) := by
  simp only [finiteDefect_iff]
  exact avoid_regions FiniteDefect .bot (fun _ _ => .sup) μ

/-- The projection at any degree of generality, with uniqueness
among all extensions imposed in the countable chain case below. -/
def extendiblePart (μ : FiniteLaw X) := (extension_projection μ).choose

theorem greatest_extendible (μ : FiniteLaw X) :
    IsGreatest {ν : FiniteLaw X | ν ≤ μ ∧ ν.BooleanContinuity} μ.extendiblePart :=
  (extension_projection μ).choose_spec.1

theorem rare_projection (cc : ComplementedCCC (SigmaSublocale X)) (μ : FiniteLaw X)
    (A : SigmaSublocale X) :
    μ.extendiblePart.price A =
      μ.price A - ⨆ R : {R : SigmaSublocale X // IsRare R}, μ.price (R.val ⊓ A) := by
  obtain ⟨ν,h,e⟩ := avoid_regions IsRare IsRare.bot
    (fun _ _ a b => IsRare.sup_iff.mpr ⟨a,b⟩) μ
  have g := μ.greatest_extendible
  simp only [boolean_iff_rare cc] at g
  rw [g.unique h,e]

theorem projection_eq_ac (cc : ComplementedCCC (SigmaSublocale X)) {η : FiniteLaw X}
    (k : ∀ ν : FiniteLaw X,
      (∃ ρ : SigmaValuation (SigmaSublocale X), ρ.onOpens = ν.val) ↔ ν.AC η)
    (μ : FiniteLaw X) : μ.extendiblePart = η.acPart μ := by
  apply (μ.greatest_extendible).unique
  simp only [← extension_iff_boolean cc,k]
  exact (splitLaw _ _).greatest_ac

end SigmaValuation.FiniteLaw
end
