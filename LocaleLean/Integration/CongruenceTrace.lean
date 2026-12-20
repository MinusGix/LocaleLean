/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CongruenceLaw
import LocaleLean.Congruence.Quotient
import LocaleLean.Integration.Product

/-! # The least extension on congruences and the unique continuous one

Restriction along the closed congruence map and continuous extension
give inverse order isomorphisms for the sublaw order. Among all
extensions the continuous one is pointwise least. Every extension
agrees with it on complemented congruences.
-/

open scoped ENNReal
open SigmaCompleteLattice OrderDual
noncomputable section
namespace SigmaValuation.FiniteLaw
open SigmaSublocale (openSub closedSub Constructible)
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
local notation "D" => (SigmaSublocale X)ᵒᵈ

open Classical in
/-- Restriction along the closed congruences. -/
def onClosed (ρ : FiniteLaw D) : FiniteLaw X :=
  ⟨ρ.val.map CongruenceFrame.closedSubHom,⟨ρ.ne_top _⟩⟩

theorem onClosed_apply (ρ : FiniteLaw D) (x : X) :
    ρ.onClosed x = ρ (toDual (closedSub x)) := rfl

theorem onClosed_top (ρ : FiniteLaw D) : ρ.onClosed ⊤ = ρ ⊤ := by
  classical
  rw [onClosed_apply,CongruenceFrame.closedSub_top]
  rfl

@[simp] theorem onClosed_congruence (μ : FiniteLaw X) : μ.congruenceLaw.onClosed = μ :=
  ext μ.congruence_closed

theorem onClosed_mono : Monotone (onClosed (X := X)) := by
  intro ρ τ h
  obtain ⟨ν,rfl⟩ := le_iff_exists.mp h
  exact le_iff_exists.mpr ⟨ν.onClosed,rfl⟩

variable (ρ : FiniteLaw (SigmaSublocale X)ᵒᵈ)

/-- A competing extension yields a sublaw carried by A. Its total
is bounded by the Boolean price, in the opposite order. -/
theorem congruence_le (A : SigmaSublocale X) :
    ρ.onClosed.congruenceLaw (toDual A) ≤ ρ (toDual A) := by
  let a := toDual A
  let ν : FiniteLaw D := ⟨ρ.val.restrictClosed a,
    ⟨ne_top_of_le_ne_top (ρ.ne_top _) (ρ.val.restrictClosed_le a _)⟩⟩
  let τ : FiniteLaw D := ⟨ρ.val.restrict a,⟨ρ.ne_top _⟩⟩
  have l : ν ≤ ρ := le_iff_exists.mpr ⟨τ,ext (ρ.val.restrictClosed_add a)⟩
  have c : ν.onClosed.carrier ≤ A := by
    apply carrier_le.mpr
    intro x y h
    change ρ (a ⊔ toDual (closedSub x)) - ρ a = ρ (a ⊔ toDual (closedSub y)) - ρ a
    have e : a ⊔ toDual (closedSub x) = a ⊔ toDual (closedSub y) := by
      change A ⊓ closedSub x = A ⊓ closedSub y
      rw [inf_comm A,inf_comm A]
      exact (closedSub_inf_eq_iff_rel A x y).mpr h
    rw [e]
  have k : ν.onClosed ⊤ ≤ ρ.onClosed.price A :=
    eval_le (le_part.mpr ⟨onClosed_mono l,c⟩) _
  rw [onClosed_top] at k
  change ρ (a ⊔ ⊤) - ρ a ≤ ρ.onClosed.price A at k
  rw [sup_top_eq,tsub_le_iff_left] at k
  rw [congruence_apply,onClosed_top,tsub_le_iff_right]
  exact k

theorem congruence_complemented {A : SigmaSublocale X} (c : IsComplemented A) :
    ρ.onClosed.congruenceLaw (toDual A) = ρ (toDual A) := by
  obtain ⟨B,h⟩ := c
  refine le_antisymm (ρ.congruence_le A) ?_
  apply (ENNReal.add_le_add_iff_right (ρ.onClosed.congruenceLaw.ne_top (toDual B))).mp
  refine (add_le_add_right (ρ.congruence_le B) _).trans ?_
  rw [← ρ.val.map_sup_of_Disjoint h.dual.disjoint,
    ← ρ.onClosed.congruenceLaw.val.map_sup_of_Disjoint h.dual.disjoint,h.dual.sup_eq_top,
    congruence_top,onClosed_top]

theorem congruence_unique (h : ρ.val.IsContinuous) : ρ.onClosed.congruenceLaw = ρ := by
  apply ext
  intro a
  let T := Constructible.above (ofDual a)
  let S := ofDual ⁻¹' T
  have d : DirectedOn (· ≤ ·) S := Constructible.directed _
  have n : S.Nonempty := Constructible.nonempty _
  have e : sSup S = a := Constructible.meet _
  rw [← e]
  refine (ρ.onClosed.congruence_continuous S d n).trans (Eq.trans ?_ (h S d n).symm)
  apply iSup_congr
  intro b
  apply iSup_congr
  intro m
  obtain ⟨_,k,_⟩ := Constructible.complement (show Constructible (ofDual b) from m.1)
  exact ρ.congruence_complemented ⟨_,k⟩

def congruenceIso (X : Type*) [SigmaFrame X] :
    FiniteLaw X ≃o {ν : FiniteLaw (SigmaSublocale X)ᵒᵈ // ν.val.IsContinuous} where
  toFun μ := ⟨_,μ.congruence_continuous⟩
  invFun ν := ν.val.onClosed
  left_inv := onClosed_congruence
  right_inv ν := Subtype.ext (ν.val.congruence_unique ν.property)
  map_rel_iff' := by
    intro μ ν
    refine ⟨fun l => ?_,fun l => congruence_mono l⟩
    simpa only [onClosed_congruence] using
      onClosed_mono (show μ.congruenceLaw ≤ ν.congruenceLaw from l)

end SigmaValuation.FiniteLaw
end
