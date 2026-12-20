/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.OffException

/-! # The interval of all extensions

Both extreme extensions are explicit. At one end compare every
restriction to an exact null. At the other require in addition
agreement away from an exact null. Every intermediate congruence,
including both endpoints, occurs for some change of observations.
-/

open Order SigmaSublocale SigmaCompleteLattice
noncomputable section
namespace SigmaValuation
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y] {μ : SigmaValuation X}
local notation "Q" => (μ.exactPieces)
local notation "L" => SigmaSublocale X
namespace ExactChange
variable {R : μ.exactPieces → μ.exactPieces → Prop} (h : TestCongruence R)


theorem interval (T : SigmaSublocale (Delta X)) :
    (∀ p q, T.rel (includeTest p) (includeTest q) ↔ R p q) ↔
      byCuts h ≤ T ∧ T ≤ extend R := by
  constructor
  · intro l
    refine ⟨?_,least fun _ _ => (l _ _).mpr⟩
    intro a b k p
    apply (l _ _).mp
    exact T.sup_congr k (T.refl (includeTest p))
  intro k p q
  exact ⟨fun m => (cuts_iff h _ _).mp (k.1 _ _ m),
    fun m => k.2 _ _ ((extend_iff h _ _).mpr m)⟩

theorem formula (a b : Delta X) :
    (extend R).rel a b ↔ (byCuts h).rel a b ∧ (away μ).rel a b := by
  constructor
  · intro k
    exact ⟨least (T := byCuts h) (fun _ _ => (cuts_iff h _ _).mpr) _ _ k,away_le _ _ _ k⟩
  rintro ⟨k,p,l⟩
  let f := Quotient.mkHom (extend R)
  apply SigmaSublocale.Quotient.mk_eq_mk.mp
  change f a = f b
  apply eq_of_inf_eq_sup_eq (a := f (includeTest p))
  · rw [← f.map_inf,← f.map_inf]
    exact congrArg f (Delta.ext l)
  rw [← f.map_sup,← f.map_sup]
  apply SigmaSublocale.Quotient.mk_eq_mk.mpr
  exact (extend_iff h (cut p a) (cut p b)).mpr (k p)

def change (fit : IsFitted X) (R : μ.exactPieces → μ.exactPieces → Prop) :
    X →σ (extend R).Quotient := Delta.realize fit (extend R)

variable (fit : IsFitted X)

include h in
theorem change_iff (p q : Q) :
    pullback (change fit R) p.val.val = pullback (change fit R) q.val.val ↔ R p q :=
  (Delta.realizes fit (extend R) (includeTest p) (includeTest q)).trans (extend_iff h p q)

theorem all_extensions (b : X →σ Y) :
    μ.exactKernel b = R ↔
      byCuts h ≤ Delta.compare b ∧ Delta.compare b ≤ extend R := by
  rw [← interval]
  exact ⟨fun k p q => Iff.of_eq (congrFun (congrFun k p) q),
    fun k => funext fun p => funext fun q => propext (k p q)⟩

theorem occurs (T : SigmaSublocale (Delta X)) :
    μ.exactKernel (Delta.realize fit T) = R ↔ byCuts h ≤ T ∧ T ≤ extend R := by
  rw [all_extensions h,Delta.compare_realize]

end ExactChange
end SigmaValuation
end
