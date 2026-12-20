/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.MissingMarks

/-! # A local test for the complemented marking

The support of a band is the join of the carriers of its laws.
For a faithful finite base, a band is marked just when its support
and that of its complement do not overlap.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
variable {X : Type*} [SigmaFrame X]
  {μ ν ρ τ : FiniteLaw X} {A B : SigmaSublocale X}
open LocaleLean.Integration Order
namespace Band
variable {Y : Type*} [SigmaFrame Y] {a b : Clopen (SigmaSublocale X)}
  {g : CompleteLatticeHom (Band Y) (Band X)}
variable {U V : Band X}

/-- The least region carrying every law in a band. -/
def support (U : Band X) : SigmaSublocale X := ⨆ μ : U.carrier, μ.val.carrier

theorem support_le : U.support ≤ A ↔ U ≤ ofRegion A :=
  ⟨fun e μ m => mem_region.mpr ((le_iSup (fun ν : U.carrier => ν.val.carrier)
    ⟨μ,m⟩).trans e),fun e => iSup_le fun ν => mem_region.mp (e ν.property)⟩

theorem le_support (U : Band X) : U ≤ ofRegion U.support := support_le.mp le_rfl

theorem support_mono : Monotone (support (X := X)) :=
  fun _ V t => support_le.mpr (t.trans V.le_support)

theorem support_sup (U V : Band X) : (U ⊔ V).support = U.support ⊔ V.support := by
  refine le_antisymm (support_le.mpr (sup_le ?_ ?_))
    (sup_le (support_mono le_sup_left) (support_mono le_sup_right))
  · exact U.le_support.trans (region_map.mono le_sup_left)
  exact V.le_support.trans (region_map.mono le_sup_right)

theorem support_mark (f : Random.IsFaithful μ.val) (a : Clopen (SigmaSublocale X)) :
    (mark X a).support = a.elt := by
  have e := μ.carrier_of_complemented f (show IsComplemented a.elt from ⟨_,a.isCompl'⟩)
  exact le_antisymm (support_le.mpr le_rfl) (e.ge.trans
    (mem_region.mp ((mark X a).le_support (mem_region.mpr e.le))))

theorem support_top (f : Random.IsFaithful μ.val) :
    (⊤ : Band X).support = ⊤ := by
  simpa only [map_top,Clopen.coe_top] using support_mark f ⊤

theorem joint_support (f : Random.IsFaithful μ.val) (U : Band X) :
    U.support ⊔ Uᶜ.support = ⊤ := by
  rw [← support_sup,sup_compl_eq_top,support_top f]

/-- The overlap obstructing representation by a complemented region. -/
def boundary (U : Band X) := U.support ⊓ Uᶜ.support

theorem marked_boundary (f : Random.IsFaithful μ.val) :
    U ∈ marks X ↔ U.boundary = ⊥ := by
  constructor
  · rintro ⟨c,rfl⟩
    rw [boundary,← map_compl',support_mark f,support_mark f]
    exact c.isCompl'.inf_eq_bot
  intro h
  let a : Clopen (SigmaSublocale X) :=
    ⟨_,_,IsCompl.of_eq h (joint_support f U)⟩
  refine ⟨a,le_antisymm ?_ U.le_support⟩
  have k : Uᶜ ≤ (mark X a)ᶜ := by rw [← map_compl']; exact Uᶜ.le_support
  exact compl_le_compl_iff_le.mp k

theorem support_principal (μ : FiniteLaw X) : (principal μ).support = μ.carrier := by
  refine le_antisymm (support_le.mpr ?_)
    (mem_region.mp ((principal μ).le_support (mem_principal.mpr (AC.refl μ))))
  exact single_le.mpr (mem_region.mpr le_rfl)

theorem support_principal_price (μ : FiniteLaw X) :
    μ.price (principal μ).support = μ ⊤ := by rw [support_principal,carrier_price]

end Band
end SigmaValuation.FiniteLaw
end
