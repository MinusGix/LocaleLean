/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CongruenceInterval
import LocaleLean.Integration.ConditioningFitted

/-! # Preserving prices while realizing a prescribed congruence

For a fitted source and a finite law, the least extension of any
test congruence admits a finite law preserving all region prices.
More generally the same construction extends every finite law
vanishing on the old exact nulls.
-/

open LocaleLean.Integration Conditioning
open scoped ENNReal
open Order SigmaSublocale SigmaCompleteLattice
noncomputable section
namespace SigmaValuation
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y] {μ : SigmaValuation X}
local notation "Q" => (μ.exactPieces)
local notation "L" => SigmaSublocale X
namespace ExactChange
variable {R : μ.exactPieces → μ.exactPieces → Prop} (h : TestCongruence R)

variable (fit : IsFitted X) (ν : SigmaValuation X) [IsFiniteValuation ν]
  (z : ∀ p : μ.exactPieces, ν.outerSub p.val.val = 0)

def price : SigmaValuation (Delta X) := (dualMass ν fit).map Delta.forget

instance : IsFiniteValuation (price fit ν) := by
  constructor
  change dualMass ν fit (Delta.forget ⊤) ≠ ⊤
  exact measure_ne_top _ _

theorem price_embed (u : X) : price fit ν (Delta.embed fit u) = ν u := by
  change ν ⊤ - ν.outerSub (closedSub u) = _
  rw [ν.outerSub_closedSub fit,ENNReal.sub_sub_cancel (ν.measure_ne_top _) (ν.le_map_top _)]

include z in
theorem price_agrees (a b : Delta X) (l : (away μ).rel a b) :
    price fit ν a = price fit ν b := by
  obtain ⟨p,k⟩ := l
  have m (A : L) : ν.outerSub (A ⊔ p.val.val) = ν.outerSub A := by
    apply le_antisymm _ (ν.outerSub_mono le_sup_left)
    exact le_trans le_self_add ((ν.outerSub_modular fit A p.val.val).ge.trans
      (by rw [z p,add_zero]))
  change ν ⊤ - ν.outerSub a.region = ν ⊤ - ν.outerSub b.region
  rw [← m a.region,k,m b.region]

def transport (fit : IsFitted X) (R : μ.exactPieces → μ.exactPieces → Prop)
    (ν : SigmaValuation X) [IsFiniteValuation ν]
    (z : ∀ p : μ.exactPieces, ν.outerSub p.val.val = 0) :
    SigmaValuation (extend R).Quotient :=
  (price fit ν).descend _ fun a b l => price_agrees fit ν z a b (away_le R a b l)

instance : IsFiniteValuation (transport fit R ν z) := by
  unfold transport
  infer_instance

theorem transport_price (u : X) : transport fit R ν z (change fit R u) = ν u :=
  price_embed fit ν u

theorem transport_outer (A : L) :
    (transport fit R ν z).outerSub (pullback (change fit R) A) = ν.outerSub A :=
  outer_pullback fit (fitted_of_clopens (Delta.clopen_quotient fit _))
    _ (transport_price fit ν z) _

variable [IsFiniteValuation μ]

def law (fit : IsFitted X) (R : μ.exactPieces → μ.exactPieces → Prop)
    : SigmaValuation (extend R).Quotient :=
  transport fit R μ fun p => p.val.property

instance : IsFiniteValuation (law fit R) := by
  unfold law transport
  infer_instance

theorem on_opens (u : X) : law fit R (change fit R u) = μ u :=
  price_embed fit μ _

theorem on_regions (A : L) :
    (law fit R).outerSub (pullback (change fit R) A) = μ.outerSub A :=
  transport_outer fit μ (fun p => p.val.property) _

theorem embedding (f : Random.IsFaithful μ) : Function.Injective (change fit R) := by
  intro a b e
  have m (x y : X) (t : change fit R x = change fit R y) : x ⊓ y = x := by
    apply f _ _ inf_le_left
    rw [← on_opens (R := R) fit (x ⊓ y),← on_opens (R := R) fit x,map_inf,t,inf_idem]
  exact le_antisymm (inf_eq_left.mp (m _ _ e)) (inf_eq_left.mp (m _ _ e.symm))

end ExactChange
end SigmaValuation
end
