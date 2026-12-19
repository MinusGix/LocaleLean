/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ClosedDensity
import LocaleLean.Integration.UnboundedSections

/-! # One coin if the alarm never rings

Ring the alarm when the rare-block average is certified above two.
The closed prize is worth at least half a coin. Every presentation by
integrable lower accounts must carry losses, with infimum zero.
-/

namespace CantorSpace
open SigmaFrame TopologicalSpace LocaleLean LocaleLean.Integration
open SigmaCompleteLattice SigmaValuation
open scoped LocaleIntegral ENNReal
noncomputable section

/-- Every open in Cantor space is a countable union of prefixes. -/
theorem prefix_cover (A : Opens (ℕ → Bool)) :
    ∃ C : ℕ → Clopen (Opens (ℕ → Bool)), σSup (fun n => (C n).elt) = A ∧
      ∀ i, C i = ⊥ ∨ ∃ (n : ℕ) (w : Fin n → Bool), C i = prefixCylinder w := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat (Σ n, Fin n → Bool)
  let B (i : ℕ) := prefixCylinder (e i).2
  let C (i : ℕ) := if (B i).elt ≤ A then B i else ⊥
  refine ⟨C, ?_, fun i => ?_⟩
  · apply le_antisymm
    · apply σSup_le
      intro i
      unfold C
      split
      · assumption
      · exact bot_le (α := Opens (ℕ → Bool))
    intro x hx
    obtain ⟨s, t, ht, hs⟩ := isOpen_pi_iff.mp A.isOpen _ hx
    let n := s.sup id + 1
    let w : Fin n → Bool := fun j => x j
    obtain ⟨i, hi⟩ := he ⟨n, w⟩
    have hb : B i = prefixCylinder w := by unfold B; rw [hi]
    have le : (B i).elt ≤ A := by
      rw [hb]
      intro y hy
      apply hs
      intro j hj
      have hjn : j < n := Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)
      have h : y j = x j := (mem_prefix _ _).mp hy ⟨j, hjn⟩
      rw [h]
      exact (ht j hj).2
    apply le_σSup (fun k => (C k).elt) i
    rw [show C i = B i from ite_eq_left le, hb]
    exact (mem_prefix _ _).mpr fun _ => rfl
  · unfold C
    split
    · exact Or.inr ⟨_, (e i).2, rfl⟩
    · exact Or.inl rfl

theorem cantor_clopen_cover (A : Opens (ℕ → Bool)) :
    ∃ C : ℕ → Clopen (Opens (ℕ → Bool)), σSup (fun n => (C n).elt) = A := by
  obtain ⟨C, h, _⟩ := prefix_cover A
  exact ⟨C, h⟩

/-- Finite words give a countable basis even after passage to the quotient.
Only this presentation argument uses the original space of streams. -/
theorem random_prefix_cover (U : RandomOpens) :
    ∃ C : ℕ → Clopen RandomOpens, σSup (fun n => (C n).elt) = U ∧
      ∀ i, C i = ⊥ ∨ ∃ (n : ℕ) (w : Fin n → Bool), C i = (prefixCylinder w).map randomMap := by
  classical
  induction U using SigmaSublocale.Quotient.inductionOn
  rename_i A
  obtain ⟨C, h, hc⟩ := prefix_cover A
  refine ⟨fun i => (C i).map randomMap, ?_, fun i => ?_⟩
  · change σSup (fun i => randomMap (C i).elt) = randomMap A
    rw [← randomMap.map_σSup, h]
  · dsimp only
    rcases hc i with e | ⟨n, w, e⟩
    · rw [e]
      exact .inl (Clopen.ext randomMap.map_bot)
    · rw [e]
      exact .inr ⟨n, w, rfl⟩

theorem random_clopen_cover (U : RandomOpens) :
    ∃ C : ℕ → Clopen RandomOpens, σSup (fun n => (C n).elt) = U := by
  obtain ⟨C, h, _⟩ := random_prefix_cover U
  exact ⟨C, h⟩

theorem random_prefix_top (n : ℕ) :
    (Finset.univ.sup fun w : Fin n → Bool => randomMap (prefixCylinder w).elt) = ⊤ := by
  classical
  have h : (Finset.univ.sup fun w : Fin n → Bool => (prefixCylinder w).elt) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨w, hw, _⟩ := existsUnique_prefix n x
    exact Finset.le_sup (f := fun w => (prefixCylinder w).elt) (Finset.mem_univ w) hw
  have map (s : Finset (Fin n → Bool)) :
      (s.sup fun w => randomMap (prefixCylinder w).elt) =
        randomMap (s.sup fun w => (prefixCylinder w).elt) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s _ ih => rw [Finset.sup_insert, Finset.sup_insert, randomMap.map_sup, ih]
  rw [map, h, randomMap.map_top]

theorem random_prefix_le {m n : ℕ} (h : m ≤ n) (w : Fin n → Bool) :
    randomMap (prefixCylinder w).elt ≤
      randomMap (prefixCylinder fun i : Fin m => w (Fin.castLE h i)).elt := by
  apply randomMap.monotone
  intro x hx
  exact (mem_prefix _ _).mpr fun i => (mem_prefix _ _).mp hx (Fin.castLE h i)

namespace NoAlarm
open RareBlocks

def alarm : RandomOpens := average.above 2

def prize : SignedLayer randomValuation := closedIndicator randomValuation alarm

theorem value_on (V : RandomOpens) :
    0 ≤ prize.integralOn V ∧ prize.integralOn V ≤ (randomValuation V).toReal := by
  rw [prize, closedIndicator_integralOn]
  exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono (randomValuation.measure_ne_top V)
    (randomValuation.restrictClosed_le alarm V)⟩

theorem half_le : 1 / 2 ≤ prize.integral := by
  have h := layerIntegral_markov randomValuation average 2
  rw [average_integral] at h
  have hr := ENNReal.toReal_mono ENNReal.one_ne_top h
  norm_num [ENNReal.toReal_mul] at hr
  rw [SignedLayer.integral, prize, closedIndicator_integralOn, restrictClosed_apply,
    inf_top_eq, ENNReal.toReal_sub_of_le (randomValuation.le_map_top alarm)
      (randomValuation.measure_ne_top ⊤), IsProbabilityValuation.measure_top, ENNReal.toReal_one]
  unfold alarm
  linarith

theorem no_complement : ¬ ∃ V, IsCompl alarm V := by
  rintro ⟨V, h⟩
  have hc := h.sup_eq_top
  rw [dense_tail 2 V h.inf_eq_bot, sup_bot_eq] at hc
  have hl := half_le
  rw [SignedLayer.integral, prize, closedIndicator_integralOn, restrictClosed_apply, hc] at hl
  norm_num at hl

theorem no_lower_density :
    ¬ ∃ f : 𝓛₊ RandomOpens, f •ₗ randomValuation = randomValuation.restrictClosed alarm :=
  fun h => no_complement ((restrictClosed_density_iff _ _ randomValuation_faithful).mp h)

theorem loss_pos (p : IntegrablePair randomValuation) (hp : SignedLayer.mk p = prize) :
    0 < ∫ₗ p.neg ∂randomValuation :=
  closedIndicator_loss_pos _ _ randomValuation_faithful no_complement p hp

theorem small_loss {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ p : IntegrablePair randomValuation, SignedLayer.mk p = prize ∧
      (∫ₗ p.neg ∂randomValuation) < ε := by
  obtain ⟨C, hC⟩ := random_clopen_cover alarm
  obtain ⟨p, hp, hl, _⟩ := closedIndicator_small_loss randomValuation _ C hC hε
  exact ⟨p, hp, hl⟩

/-- Any absolutely integrable continuous game with this average incurs
a strictly positive expected loss, whatever the auxiliary space. -/
theorem game_loss_pos {Y : Type} [SigmaFrame Y] [DecidableEq RandomOpens] [DecidableEq Y]
    {ν : SigmaValuation Y} {F : Reals.C (RandomOpens ⊗σ Y)}
    (hf : LayerIntegrable (randomValuation ⊗ᵥ ν) F) (h : signedInnerIntegral hf = prize) :
    0 < ∫ₗ (NonnegFunction.negPart F).toLower ∂(randomValuation ⊗ᵥ ν) := by
  have pos := loss_pos hf.parts.inner h
  change 0 < ∫ₗ innerIntegral ν hf.parts.neg ∂randomValuation at pos
  rw [layerIntegral_innerIntegral] at pos
  exact pos

end NoAlarm
end
end CantorSpace
