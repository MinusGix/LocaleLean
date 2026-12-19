/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.TailLaws
import LocaleLean.Integration.NullStructure

/-! # Summable errors and change of law

The first Borel–Cantelli lemma, local last-occurrence certificates, and
an ε–δ test for inclusion of random sublocales.
-/

open scoped LocaleIntegral ENNReal Topology
open SigmaCompleteLattice SigmaValuation
open SigmaSublocale (IsFitted openSub)
namespace LocaleLean.Integration.TailLaw
open Conditioning
noncomputable section
variable {X : Type*} [SigmaFrame X] (E : ℕ → X)

def after (N : ℕ) := σSup fun i => E (i + N)

theorem after_antitone : Antitone (after E) := by
  intro n m h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  apply σSup_le
  intro i
  rw [add_comm n d, ← add_assoc]
  exact le_σSup (fun k => E (k + n)) (i + d)

/-- Occurrence at arbitrarily late stages. -/
def infinitelyOften := SigmaSublocale.iInf fun N => openSub (after E N)

theorem countable_subadditive (μ : SigmaValuation X) :
    μ (σSup E) ≤ ∑' n, μ (E n) := by
  rw [σSup_eq_σSup_partialSup, μ.σcontinuous (partialSup_mono E), ENNReal.tsum_eq_iSup_nat]
  apply iSup_mono
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [partialSup_succ, Finset.sum_range_succ, add_comm]
    exact (μ.map_sup _ _).trans (add_le_add le_rfl ih)

variable {E} {μ : SigmaValuation X}

/-- No independence, finite total mass or fittedness is needed here. -/
theorem borel_cantelli (h : (∑' n, μ (E n)) ≠ ⊤) :
    μ.outerSub (infinitelyOften E) = 0 := by
  apply le_zero_iff.mp
  apply ge_of_tendsto' (ENNReal.tendsto_sum_nat_add _ h)
  intro n
  exact (μ.outerSub_le_of_le (SigmaSublocale.iInf_le _ n)).trans
    (countable_subadditive (fun i => E (i + n)) μ)

variable [IsFiniteValuation μ] (fit : IsFitted X)

/-- A single bounded price gives clopen patches on which every later
occurrence is ruled out, with one deadline per patch. -/
theorem local_last (h : (∑' n, μ (E n)) ≠ ⊤) :
    ∃ (f : 𝓛₊ X) (hf : f ≤ 1) (V : ℕ → Space fit (boundedPrice μ f hf)),
      Monotone V ∧ σSup V = ⊤ ∧ ∀ i, IsComplemented (V i) ∧ ∃ N, ∀ n ≥ N,
        base fit (boundedPrice μ f hf) (E n) ⊓ V i = ⊥ := by
  let A := fun _ : ℕ => after E
  have he : exception A ≤ infinitelyOften E := SigmaSublocale.iSup_le _ _ fun _ => le_rfl
  have hz : μ.outerSub (exception A) = 0 := le_zero_iff.mp
    ((μ.outerSub_mono he).trans (borel_cantelli h).le)
  obtain ⟨f, hf, _, V, _, m, c, good⟩ :=
    (null_iff_deadlines fit (A := A) (fun _ => after_antitone E)).mp hz
  refine ⟨f, hf, V, m, c, fun i => ⟨⟨_, (good i).1.symm⟩, ?_⟩⟩
  obtain ⟨N, d⟩ := (good i).2.2 0
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm]
  exact bot_unique ((inf_le_inf_right _ ((base fit _).monotone
    (le_σSup (fun j => E (j + N)) k))).trans d.le)

end
end LocaleLean.Integration.TailLaw

namespace Random
open LocaleLean.Integration.TailLaw
variable {X : Type*} [SigmaFrame X] (μ ν : SigmaValuation X)
  [IsFiniteValuation μ] [IsFiniteValuation ν] (fit : IsFitted X)

include fit in
/-- Uniform absolute continuity holds even on arbitrary sublocales. -/
theorem uniform_of_ran_le (h : ran ν ≤ ran μ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Z, (μ.outerSub Z).toReal < δ → (ν.outerSub Z).toReal < ε := by
  by_contra! bad
  let r : ℝ≥0∞ := 2⁻¹
  have rp : r ≠ 0 := ENNReal.inv_ne_zero.mpr (by simp)
  have counter (n : ℕ) : ∃ U, μ U < r ^ n ∧ ENNReal.ofReal ε ≤ ν U := by
    have fin : r ^ n ≠ ⊤ := ENNReal.pow_ne_top (by simp [r])
    obtain ⟨Z, hz, hz'⟩ := bad _ (ENNReal.toReal_pos (pow_ne_zero n rp) fin)
    have lt := (ENNReal.toReal_lt_toReal
      (ne_top_of_le_ne_top (μ.measure_ne_top _) (μ.outerSub_le_top Z)) fin).mp hz
    obtain ⟨U, hU⟩ := iInf_lt_iff.mp lt
    obtain ⟨le, cheap⟩ := iInf_lt_iff.mp hU
    exact ⟨U, cheap, (ENNReal.ofReal_le_of_le_toReal hz').trans (ν.outerSub_le_of_le le)⟩
  choose U hu hv using counter
  have fin : (∑' n, μ (U n)) ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (tsum_le_tsum fun i => (hu i).le)
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_ne_top.mpr (tsub_pos_of_lt
      (show r < 1 by exact ENNReal.inv_lt_one.mpr (by norm_num))).ne'
  have z := (ran_le_iff_null μ fit ν).mp h _ (borel_cantelli fin)
  have pos : ENNReal.ofReal ε ≤ ν.outerSub (infinitelyOften U) := by
    rw [infinitelyOften, mass_decreasing ν fit (after_antitone U)]
    apply le_iInf
    intro n
    have a : U n ≤ after U n := by
      simpa only [Nat.zero_add, after] using (le_σSup (fun i => U (i+n)) 0)
    exact (hv n).trans (ν.mono a)
  exact (ENNReal.ofReal_pos.mpr he).not_ge (pos.trans z.le)

end Random
