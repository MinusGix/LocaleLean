/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.MinimalChange

/-! # The order of possible survival patterns

The order obtained from exact nulls alone is the interval above
agreement off an exact exception in the sublocale lattice of the
opposite Gδ logic. Unions are computed as ordinary unions.
-/

open Order SigmaSublocale SigmaCompleteLattice
noncomputable section
namespace SigmaValuation
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y] {μ : SigmaValuation X}
local notation "Q" => (μ.exactPieces)
local notation "L" => SigmaSublocale X
namespace ExactChange
variable (fit : IsFitted X) {R : μ.exactPieces → μ.exactPieces → Prop}
  {b : X →σ Y} {T : SigmaSublocale (Delta X)} {S : Set μ.exactPieces}


def trace (μ : SigmaValuation X) (T : SigmaSublocale (Delta X)) : Set μ.exactPieces :=
  {p | ¬ T.rel (includeTest p) ⊤}

theorem trace_mono (μ : SigmaValuation X) : Monotone (trace μ) :=
  fun _ _ l _ n e => n (l _ _ e)

theorem trace_compare (μ : SigmaValuation X) (b : X →σ Y) :
    trace μ (Delta.compare b) = survivors μ (pullback b) := by
  ext p
  change (pullback b _ ≠ pullback b ⊥) ↔ pullback b p.val.val ≠ ⊥
  rw [pullback_bot]
  rfl

theorem trace_realize (μ : SigmaValuation X) (T : SigmaSublocale (Delta X)) :
    trace μ T = survivors μ (pullback (Delta.realize fit T)) := by
  rw [← trace_compare,Delta.compare_realize]

theorem trace_extend (h : Survival S) : trace μ (extend (SameTests S)) = S := by
  ext p
  exact (not_congr ((extend_iff (sufficient h) p (zero μ)).trans
    (h.bottom_iff (bottom μ)))).trans not_not

include fit
theorem trace_survival (μ : SigmaValuation X) (T : SigmaSublocale (Delta X)) :
    Survival (trace μ T) := by
  rw [trace_realize fit]
  exact necessary fit (coframe_pullback _) μ

theorem trace_le_iff {U : SigmaSublocale (Delta X)} (l : away μ ≤ T) :
    trace μ U ⊆ trace μ T ↔ U ≤ T := by
  refine ⟨fun k => ?_,fun k => trace_mono μ k⟩
  rw [trace_realize fit μ U,trace_realize fit μ T] at k
  have e := compare_le fit (realizes_retains fit l) k
  rwa [Delta.compare_realize,Delta.compare_realize] at e

def intervalIso (fit : IsFitted X) (μ : SigmaValuation X) :
    Set.Ici (away μ) ≃o {s : Set μ.exactPieces // Survival s} where
  toFun T := ⟨trace μ T.val,trace_survival fit _ _⟩
  invFun s := ⟨extend (SameTests s.val),away_le _⟩
  left_inv T := Subtype.ext (le_antisymm
    ((trace_le_iff fit T.property).mp
      (trace_extend (trace_survival fit μ T.val)).le)
    ((trace_le_iff fit (away_le _)).mp
      (trace_extend (trace_survival fit μ T.val)).ge))
  right_inv s := Subtype.ext (trace_extend s.property)
  map_rel_iff' {_a b} := trace_le_iff fit b.property

theorem union (D : Set (Set μ.exactPieces)) (h : ∀ s ∈ D, Survival s) :
    Survival (⋃₀ D) := by
  let U := (fun s => extend (SameTests s)) '' D
  have k : trace μ (SupSet.sSup U) = ⋃₀ D := by
    ext p
    constructor
    · intro n
      by_contra e
      apply n
      rintro _ ⟨s,l,rfl⟩
      have r : p ∉ trace μ (extend (SameTests s)) :=
        fun m => e (Set.mem_sUnion.mpr ⟨s,l,trace_extend (h _ l) ▸ m⟩)
      exact not_not.mp r
    rintro e
    obtain ⟨s,l,k⟩ := Set.mem_sUnion.mp e
    rw [← trace_extend (h _ l)] at k
    exact trace_mono μ (_root_.le_sSup (Set.mem_image_of_mem _ l)) k
  rw [← k]
  exact trace_survival fit _ _

end ExactChange
end SigmaValuation
end
