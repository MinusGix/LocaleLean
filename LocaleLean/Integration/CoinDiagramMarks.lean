/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CoinDiagram

/-! # Reading the distinguished subsets of the inverse limit

A global exception is detected on one coordinate. Keeping the standard
coin opens marked at the nodes recovers all global opens. The incidence
of the global null order with the reconstructed lattice needs no marks.
-/

open SigmaValuation SigmaCompleteLattice LocaleLean.Integration
noncomputable section
namespace CantorSpace
open NullPieces NoAlarm
variable {Y : Type*} [SigmaFrame Y] {ν : SigmaValuation Y}
local notation "X" => RandomOpens
namespace CoinCopy
variable {c d : CoinCopy ν} {ι : Type*}
open Order SigmaSublocale
local notation "W" => ExactCompletion Exact
local notation "μ" => randomValuation

/-- The largest section with the specified upper bound in coordinate c. -/
def FromStage (D : Compatible ν) (c : CoinCopy ν) (u : W) :=
  ∀ B : Compatible ν, B ≤ D ↔ B.val c ≤ u

variable (h : Covers ν) {A : SigmaSublocale Y}

theorem Covers.le_iff (A : SigmaSublocale Y) (c : CoinCopy ν) (Z : SigmaSublocale X) :
    (h.regions A).val c ≤ fromExact Z ↔ A ≤ pullback c.j Z := by
  rw [h.regions_apply,OrderIso.le_iff_le,gc_directImage_pullback]

theorem Covers.stage_iff (A : SigmaSublocale Y) (c : CoinCopy ν) (Z : SigmaSublocale X) :
    FromStage (h.regions A) c (fromExact Z) ↔ A = pullback c.j Z := by
  constructor
  · intro k
    exact le_antisymm ((h.le_iff _ _ _).mp ((k _).mp le_rfl))
      (h.regions.le_iff_le.mp ((k _).mpr ((h.le_iff _ _ _).mpr le_rfl)))
  rintro rfl B
  obtain ⟨D,rfl⟩ := h.regions.surjective B
  rw [OrderIso.le_iff_le,h.le_iff]

theorem Covers.exact_iff (A : SigmaSublocale Y) :
    (ν.outerSub A = 0 ∧ IsGDelta A) ↔ ∃ c, ∃ p : Exact,
      FromStage (h.regions A) c (ExactCompletion.principal p) := by
  constructor
  · rintro ⟨n,g⟩
    obtain ⟨c,p,e⟩ := h.system.exact_onto (f := fun _ => μ) h.system_price ⟨⟨_,n⟩,g⟩
    refine ⟨c,p,?_⟩
    rw [← fromExact_principal,h.stage_iff]
    exact (congrArg (fun q : ν.exactPieces => q.val.val) e).symm
  rintro ⟨c,p,e⟩
  rw [← fromExact_principal,h.stage_iff] at e
  rw [e]
  exact ⟨(pullExact c.j c.price p).val.property,(pullExact c.j c.price p).property⟩

theorem Covers.null_iff (A : SigmaSublocale Y) :
    ν.outerSub A = 0 ↔ ∃ c, ∃ p : Exact,
      (h.regions A).val c ≤ ExactCompletion.principal p := by
  constructor
  · intro n
    obtain ⟨G,le,g⟩ := null_gdelta_envelope ν ⟨A,n⟩
    obtain ⟨c,p,e⟩ := (h.exact_iff _).mp ⟨G.property,g⟩
    exact ⟨c,p,(e _).mp (h.regions.monotone le)⟩
  rintro ⟨c,p,e⟩
  rw [← fromExact_principal,h.le_iff] at e
  exact ν.nullPieces_lower e (pullExact c.j c.price p).val.property

theorem Covers.open_iff (A : SigmaSublocale Y) :
    A ∈ Set.range openSub ↔ ∃ c, ∃ u ∈ Set.range (fromExact ∘ openSub),
      FromStage (h.regions A) c u := by
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨c,x,rfl⟩ := h.one y
    exact ⟨c,_,Set.mem_range_self x,(h.stage_iff _ _ _).mpr (pullback_openSub _ _).symm⟩
  rintro ⟨c,_,⟨x,rfl⟩,e⟩
  exact ⟨c.j x,(pullback_openSub _ _).symm.trans ((h.stage_iff _ _ _).mp e).symm⟩

theorem Covers.mem_null (A : ν.nullPieces) (c : CoinCopy ν) (p : Exact) :
    StageOrder.atStage (P := fun _ : CoinCopy ν => Exact) arrow c p ∈ (h.null A).val ↔
      (h.regions A.val).val c ≤ ExactCompletion.principal p := by
  let := h.regular
  rw [← fromExact_principal,h.le_iff]
  exact h.system.mem_nullOrder (f := fun _ => μ) h.system_price IsRegularσFrame.fitted A
    (i := c) p

end CoinCopy
end CantorSpace
end
