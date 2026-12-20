/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.NullDetection

/-! # Splitting the null order into two factors

Pieces inside null opens and pieces inside Ran are disjoint. A local
envelope condition makes the first family an intrinsic bounded-join
ideal. If full opens have null complements, the entire null order
splits as a product. This says nothing about a product decomposition
of the ambient sublocale lattice.
-/

namespace SigmaValuation
open SigmaSublocale Order Random
variable {X : Type*} [SigmaFrame X] (μ : SigmaValuation X)

/-- Pieces contained in a single null open. -/
def inNullOpen : Set (SigmaSublocale X) := {A | ∃ U : X, μ U = 0 ∧ A ≤ openSub U}

theorem inNullOpen_lower : IsLowerSet μ.inNullOpen := by
  rintro _ _ le ⟨U, z, h⟩
  exact ⟨U, z, le.trans h⟩

theorem inNullOpen_null : μ.inNullOpen ⊆ μ.nullPieces := by
  rintro A ⟨U, z, h⟩
  exact le_zero_iff.mp ((μ.outerSub_le_of_le h).trans z.le)

/-- A single null open suffices for the pieces of this kind below
any given null sublocale. -/
def LocalNullEnvelope : Prop :=
  ∀ A ∈ μ.nullPieces, ∃ U : X, μ U = 0 ∧ ∀ B ≤ A, B ∈ μ.inNullOpen → B ≤ openSub U

/-- This ideal is defined by the ambient model. Its membership in
the completion is tested by the intrinsic poset conditions alone. -/
def nullOpenIdeal (env : μ.LocalNullEnvelope) : BoundedJoinIdeal μ.nullPieces := by
  refine ⟨{p | p.val ∈ μ.inNullOpen}, fun _ _ le h => μ.inNullOpen_lower le h, ?_⟩
  intro S sub p lub
  obtain ⟨U, z, all⟩ := env p p.property
  have null : openSub U ∈ μ.nullPieces := (μ.outerSub_openSub U).trans z
  exact ⟨U, z, (show p ≤ (⟨openSub U, null⟩ : μ.nullPieces) from
    lub.2 fun q hq => all q (lub.1 hq) (sub hq))⟩

/-- Open-bounded pieces inside a given region. -/
def inNullOpenBelow (Y : SigmaSublocale X) := μ.inNullOpen ∩ Set.Iic Y

variable [IsFiniteValuation μ] (fit : IsFitted X)
include fit

theorem inNullOpen_disjoint {A} (h : A ∈ μ.inNullOpen) : Disjoint A (ran μ) := by
  obtain ⟨U, z, le⟩ := h
  have e : (ran μ).rel ⊥ U :=
    (ran_rel_iff μ fit _ _).mpr (by simp [z])
  have ne : (openSub U ⊓ ran μ).rel ⊥ ⊤ := by
    rw [openSub_inf_rel, bot_inf_eq, top_inf_eq]
    exact e
  exact Disjoint.mono_left le (disjoint_iff.mpr
    (bot_unique fun a b _ => rel_of_rel_bot_top _ ne a b))

/-- Failure of surjectivity even when all null traces separate.
The ideal covers top but it omits every nonzero null piece inside Ran. -/
theorem nullOpenIdeal_not_realized (env : μ.LocalNullEnvelope)
    (cover : SupSet.sSup μ.inNullOpen = ⊤) (det : μ.NullDetects) (pos : μ ⊤ ≠ 0) :
    ¬ ∃ A, BoundedJoinIdeal.trace μ.nullPieces_lower A = μ.nullOpenIdeal env := by
  rintro ⟨A, eq⟩
  have top : A = ⊤ := by
    apply top_unique
    rw [← cover]
    apply _root_.sSup_le
    intro B hb
    let p : μ.nullPieces := ⟨B, μ.inNullOpen_null hb⟩
    exact (show p ∈ (BoundedJoinIdeal.trace μ.nullPieces_lower A).val by rw [eq]; exact hb)
  have ne : ran μ ≠ ⊥ := fun h => pos (by
    rw [← ran_measure μ fit, h, μ.outerSub_bot])
  obtain ⟨N, le, nz, null⟩ := det (ran μ) ne
  let p : μ.nullPieces := ⟨N, null⟩
  have mem : p ∈ (μ.nullOpenIdeal env).val := by
    rw [← eq, top]
    exact le_top (a := N)
  exact nz ((μ.inNullOpen_disjoint fit mem).eq_bot_of_le le)

/-- Full-measure opens having actual null complements suffices to recover
Ran as the common complement of the null opens. -/
theorem le_ran_of_disjoint_null_opens (full : ∀ U, μ U = μ ⊤ → ∃ V, μ V = 0 ∧ IsCompl U V)
    {A : SigmaSublocale X} (h : ∀ U, μ U = 0 → Disjoint A (openSub U)) : A ≤ ran μ := by
  rw [ran_eq_sInf_openSub μ fit]
  apply _root_.le_sInf
  rintro _ ⟨U, hu, rfl⟩
  obtain ⟨V, z, c⟩ := full U hu
  have comp : IsCompl (openSub U) (openSub V) :=
    IsCompl.of_eq (by rw [← openSub_inf, c.inf_eq_bot, openSub_bot])
      (by rw [← openSub_sup, c.sup_eq_top, openSub_top])
  exact comp.le_left_iff.mpr (h V z)

variable (env : μ.LocalNullEnvelope) (full : ∀ U, μ U = μ ⊤ → ∃ V, μ V = 0 ∧ IsCompl U V)
include env full

/-- Every null piece splits into a piece of Ran and one in a null open. -/
theorem null_split {A : SigmaSublocale X} (null : A ∈ μ.nullPieces) :
    ∃ B ∈ μ.inNullOpen, A = (A ⊓ ran μ) ⊔ B := by
  obtain ⟨U, z, all⟩ := env A null
  have sub : A ⊓ closedSub U ≤ ran μ := by
    apply μ.le_ran_of_disjoint_null_opens fit full
    intro V hv
    have le := all (A ⊓ openSub V) inf_le_left ⟨V, hv, inf_le_right⟩
    rw [disjoint_iff, inf_right_comm]
    exact bot_unique ((inf_le_inf_right _ le).trans (openSub_inf_closedSub_eq_bot U).le)
  refine ⟨A ⊓ openSub U, ⟨U, z, inf_le_right⟩, le_antisymm ?_ (sup_le inf_le_left inf_le_left)⟩
  calc
    A = A ⊓ closedSub U ⊔ A ⊓ openSub U := by
      rw [← inf_sup_left, (closedSub_isCompl_openSub _).sup_eq_top, inf_top_eq]
    _ ≤ _ := sup_le_sup (le_inf inf_le_left sub) le_rfl

/-- The product description holds on every interval containing Ran. -/
noncomputable def nullSplitIso (Y : SigmaSublocale X) (inc : ran μ ≤ Y) :
    ↥(μ.nullBelow (ran μ)) × ↥(μ.inNullOpenBelow Y) ≃o ↥(μ.nullBelow Y) := by
  let join (p : ↥(μ.nullBelow (ran μ)) × ↥(μ.inNullOpenBelow Y)) : ↥(μ.nullBelow Y) := by
    refine ⟨p.1.val ⊔ p.2.val, ?_, sup_le (p.1.property.2.trans inc) p.2.property.2⟩
    have mod := μ.outerSub_modular fit p.1.val p.2.val
    have z : μ.outerSub p.2.val = 0 := μ.inNullOpen_null p.2.property.1
    rw [p.1.property.1, z, zero_add] at mod
    exact le_zero_iff.mp (le_self_add.trans mod.ge)
  have order (p q) : join p ≤ join q ↔ p ≤ q := by
    change p.1.val ⊔ p.2.val ≤ q.1.val ⊔ q.2.val ↔
      p.1.val ≤ q.1.val ∧ p.2.val ≤ q.2.val
    refine ⟨fun h => ?_, fun h => sup_le_sup h.1 h.2⟩
    have d := (μ.inNullOpen_disjoint fit q.2.property.1).symm.mono_left p.1.property.2
    have d' := (μ.inNullOpen_disjoint fit p.2.property.1).mono_right q.1.property.2
    constructor
    · have eq := inf_eq_left.mpr (le_sup_left.trans h)
      rw [inf_sup_left, d.eq_bot, sup_bot_eq] at eq
      exact eq.ge.trans inf_le_right
    have eq := inf_eq_left.mpr (le_sup_right.trans h)
    rw [inf_sup_left, d'.eq_bot, bot_sup_eq] at eq
    exact eq.ge.trans inf_le_right
  refine OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff join order) (fun A => ?_)
  obtain ⟨B, mem, eq⟩ := μ.null_split fit env full (A := A.val) A.property.1
  have below : B ≤ Y := le_sup_right.trans (eq.ge.trans A.property.2)
  exact ⟨(⟨A.val ⊓ ran μ, μ.nullPieces_lower inf_le_left A.property.1, inf_le_right⟩,
    ⟨B, mem, below⟩), Subtype.ext eq.symm⟩

end SigmaValuation
