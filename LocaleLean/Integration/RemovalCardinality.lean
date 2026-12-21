/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.MonotoneReadings
import LocaleLean.Integration.ExactRemoval

/-! # The least number of disappearance tests

Use one bounded price per exact exception. The answers on a null
region are its full σ-filter of exact supersets and hence classify
it with its order. On the random coin even injectivity on dense
exceptions with no nonempty exact subpart requires continuum many
tests, regardless of how the new observations are chosen.
-/

open SigmaValuation SigmaSublocale LocaleLean.Integration Conditioning
open scoped LocaleIntegral
noncomputable section
namespace SigmaValuation
variable {X : Type*} [SigmaFrame X] (μ : SigmaValuation X) [IsFiniteValuation μ]
  (fit : IsFitted X) (faith : Random.IsFaithful μ)

include faith in
theorem removal_family :
    ∃ (f : μ.exactPieces → 𝓛₊ X) (b : ∀ q, f q ≤ 1),
      ∀ (N : μ.nullPieces) q, pullback (base fit (boundedPrice μ (f q) (b q))) N.val = ⊥ ↔
        q ∈ (μ.exactReconstruction fit N).val := by
  choose f b k using fun q : μ.exactPieces =>
    (exact_removal_iff μ fit faith q.val.val).mpr ⟨q.val.property,q.property⟩
  exact ⟨f,b,fun N q => k q N.val⟩

end SigmaValuation
namespace CantorSpace.NullPieces
open NoAlarm BlockCodes
local notation "X" => RandomOpens
variable {ι : Type*} {T : ι → Type*} [∀ i, SigmaFrame (T i)] (b : ∀ i, X →σ T i)

/-- A lower bound even on the interval of exceptions from the block construction. -/
theorem removal_lower
    (d : ∀ A B : ↥Regions, A < B → B.val ≤ universal →
      (∀ i, pullback (b i) A.val = ⊥ ↔ pullback (b i) B.val = ⊥) → False) :
    Nonempty (ℝ ↪ ι) := by
  let p := fun i (A : ↥Regions) => pullback (b i) A.val ≠ ⊥
  have m (i) : Monotone (p i) :=
    fun _ _ l e k => e (bot_unique ((pullback_mono _ l).trans k.le))
  refine binary_lower p m ?_
  intro A B l t
  by_contra! h
  exact d A B l t fun i => not_iff_not.mp ⟨fun x => m i l.le x,fun y => h i y⟩

theorem removal_bound (d : ∀ A B : Piece,
    (∀ i, pullback (b i) A.val = ⊥ ↔ pullback (b i) B.val = ⊥) → A = B) :
    Nonempty (ℝ ↪ ι) := by
  refine removal_lower b ?_
  intro A B l _ k
  have e := d ⟨A.val,A.property.2.1⟩ ⟨B.val,B.property.2.1⟩ k
  exact l.ne (Subtype.ext (congrArg (fun p : Piece => p.val) e))

theorem removal_upper :
    ∃ (f : ℝ → 𝓛₊ X) (c : ∀ r, f r ≤ 1), ∀ A B : Piece,
      A ≤ B ↔ ∀ r, pullback (base random_fitted (boundedPrice randomValuation (f r) (c r)))
        B.val = ⊥ → pullback (base random_fitted
          (boundedPrice randomValuation (f r) (c r))) A.val = ⊥ := by
  obtain ⟨e⟩ := Cardinal.eq.mp (Cardinal.mk_real.trans Cardinal.mk_set_nat.symm)
  obtain ⟨k⟩ := exact_size
  let j := e.trans k.symm
  obtain ⟨f,c,t⟩ := randomValuation.removal_family random_fitted randomValuation_faithful
  refine ⟨fun r => f (j r),fun r => c (j r),fun A B => ⟨?_,?_⟩⟩
  · exact fun l _ h => bot_unique ((pullback_mono _ l).trans h.le)
  intro h
  apply (randomValuation.exactBasis random_fitted).determine
  intro q x m
  obtain ⟨r,e⟩ := j.surjective ⟨q,x⟩
  have u := (t B (j r)).mpr (by rw [e]; exact m)
  have v := (t A (j r)).mp (h r u)
  rw [e] at v
  exact v

end CantorSpace.NullPieces
end
