/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.ExactBorelCantelli
import LocaleLean.Integration.RemovalTests
import LocaleLean.Integration.MartingaleDivergence

/-! # Comparing the classes of exceptional sublocales

Exact infinite loci, exact removal by a bounded price and exact
infinitely-often loci of summably rare clopens all select the same
class. Countably many kinds of error give countable joins of this
class. On random Cantor space none of them can isolate a nonempty
part of the smallest dense sublocale.
-/

open scoped ENNReal LocaleIntegral
namespace LocaleLean.Integration.TailLaw
open SigmaValuation Conditioning
open SigmaSublocale (IsFitted IsGDelta RemovesExactly)
noncomputable section
variable {X : Type*} [SigmaFrame X] (μ : SigmaValuation X) [IsFiniteValuation μ]

/-- A single criterion for three exact realizations of an exception. -/
theorem exact_exception (fit : IsFitted X) (faith : Random.IsFaithful μ)
    (gen : ClopenGenerated X) (Z : SigmaSublocale X) :
    let Q := μ.outerSub Z = 0 ∧ Z.IsGDelta
    (Q ↔ ∃ f : 𝓛₊ X, (∫ₗ f ∂μ) ≠ ⊤ ∧ infiniteLocus f = Z) ∧
    (Q ↔ ∃ (f : 𝓛₊ X) (hf : f ≤ 1), RemovesExactly (base fit (boundedPrice μ f hf)) Z) ∧
    (Q ↔ ∃ A : ℕ → Clopen X, (∑' n, μ (A n).elt) ≠ ⊤ ∧
      infinitelyOften (fun n => (A n).elt) = Z) :=
  ⟨(exact_infinite_iff μ).symm, (exact_removal_iff μ fit faith Z).symm,
    (clopen_errors_iff μ gen Z).symm⟩

/-- A different error test for each requirement. One may prescribe a
separate positive budget for each row, for example a summable sequence. -/
theorem countable_errors_iff (gen : ClopenGenerated X) (Z : SigmaSublocale X)
    {r : ℕ → ℝ} (pos : ∀ k, 0 < r k) :
    (∃ A : ℕ → ℕ → Clopen X, (∀ k, (∑' n, μ (A k n).elt) < ENNReal.ofReal (r k)) ∧
      exception (fun k => after (fun i => (A k i).elt)) = Z) ↔
    μ.outerSub Z = 0 ∧ ∃ G : ℕ → SigmaSublocale X, (∀ k, IsGDelta (G k)) ∧
      SigmaSublocale.iSup G = Z := by
  constructor
  · rintro ⟨A, h, rfl⟩
    refine ⟨outerSub_iSup_null (fun k => ?_), _, fun k => ⟨_, rfl⟩, rfl⟩
    exact borel_cantelli (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h k).le)
  rintro ⟨null, G, g, rfl⟩
  have z (k : ℕ) : μ.outerSub (G k) = 0 := le_zero_iff.mp
    ((μ.outerSub_mono (SigmaSublocale.le_iSup _ k)).trans null.le)
  choose A cost e using fun k => clopen_errors μ gen (z k) (g k) (pos k)
  exact ⟨A, cost, congrArg SigmaSublocale.iSup (funext e)⟩

end
end LocaleLean.Integration.TailLaw

namespace CantorSpace.NullPieces
open LocaleLean.Integration SigmaValuation
local notation "D" => (densestSub : SigmaSublocale RandomOpens)

/-- The obstruction already holds for arbitrary open conditions.
There is no monotonicity, measurability or cost assumption. -/
theorem no_exception_inside (A : ℕ → ℕ → RandomOpens) (h : TailLaw.exception A ≤ D) :
    TailLaw.exception A = ⊥ := by
  apply bot_unique
  apply SigmaSublocale.iSup_le
  intro i
  exact (no_gdelta_inside ((SigmaSublocale.le_iSup _ i).trans h)
    ⟨A i, rfl⟩).le

/-- In particular no divergence sublocale of the library's finite
observation process can be exactly this nonempty null sublocale. -/
theorem divergence_ne (F : ObservationFiltration randomValuation)
    (s : ℕ → L¹ₗ randomValuation) : F.divergence s ≠ D := by
  intro h
  exact densest_nonempty (h.symm.trans (no_exception_inside
    (fun k => F.swings s (1 / (k + 1 : ℝ))) h.le))

end CantorSpace.NullPieces
