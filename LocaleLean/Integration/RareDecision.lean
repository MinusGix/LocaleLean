/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.ClopenMinima
import LocaleLean.Integration.CertificateCost

/-! # A decision can be presented by a rare bit

An old clopen prediction of an event can be made arbitrarily
accurate in mass. Disclosing only its error gives exactly the
same observer as disclosing the event itself.
-/

open scoped ENNReal symmDiff
namespace LocaleLean.Integration.EventTask
open SigmaCompleteLattice SigmaValuation Conditioning TailLaw ReportFamily Search
open SigmaSublocale (IsFitted)
noncomputable section
universe u
variable {X B : Type u} [SigmaFrame X] [SigmaFrame B] {b : X →σ B}
  {ν : SigmaValuation B} [IsFiniteValuation ν] {S : Set B}

/-- A clopen bit is known when both of its sides are reports. -/
def Known (S : Set B) (A : Clopen B) : Prop := A.elt ∈ S ∧ A.compl ∈ S

def liftBit (b : X →σ B) (K : Clopen X) : Clopen B :=
  .ofIsCompl (map_compl_pair b K.isCompl')

theorem Known.old (s : ReportFamily b S) (K : Clopen X) : Known S (liftBit b K) :=
  ⟨s.old _, s.old _⟩

variable {A C : Clopen B}

theorem Known.neg (a : Known S A) : Known S Aᶜ := ⟨a.2, a.1⟩

theorem Known.inf (s : ReportFamily b S) (a : Known S A) (c : Known S C) :
    Known S (A ⊓ C) := ⟨s.inf a.1 c.1, s.sup a.2 c.2⟩

theorem Known.sup (s : ReportFamily b S) (a : Known S A) (c : Known S C) :
    Known S (A ⊔ C) := ⟨s.sup a.1 c.1, s.inf a.2 c.2⟩

theorem Known.error (s : ReportFamily b S) (a : Known S A) (c : Known S C) :
    Known S (A ∆ C) := by
  rw [symmDiff_eq]
  exact (a.inf s c.neg).sup s (c.inf s a.neg)

theorem known_iff (s : ReportFamily b S) : Known S A ↔ Solves (decideEvent A.elt) S := by
  refine ⟨fun h => ?_, contains_decision b s A.isCompl'⟩
  obtain ⟨W, cov, ok⟩ := either_solves A.isCompl'.sup_eq_top h.1 h.2
  exact ⟨W, cov, fun i => ⟨(ok i).1, (ok i).2.imp id A.isCompl'.disjoint_left_iff.mpr⟩⟩

theorem known_error_iff (s : ReportFamily b S) (c : Known S C) :
    Known S (A ∆ C) ↔ Known S A :=
  ⟨fun h => by simpa only [symmDiff_symmDiff_cancel_right] using h.error s c,
    fun h => h.error s c⟩

/-- Except where the error bit holds, the prediction equals the event. -/
theorem predicts (A C : Clopen B) :
    A.elt ⊓ (A ∆ C).compl = C.elt ⊓ (A ∆ C).compl := by
  have e : (A ⊓ (A ∆ C)ᶜ) ∆ (C ⊓ (A ∆ C)ᶜ) = ⊥ := by
    rw [← inf_symmDiff_distrib_right, inf_compl_eq_bot]
  exact congrArg Clopen.elt (symmDiff_eq_bot.mp e)

theorem small_remainder (ν : SigmaValuation B) [IsFiniteValuation ν] (W : ℕ → B)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ n, ∀ K, Disjoint (partialSup W n) K → K ≤ σSup W → (ν K).toReal < ε := by
  have near : ν (σSup W) < (⨆ n, ν (partialSup W n)) + ENNReal.ofReal ε := by
    rw [← ν.σcontinuous (partialSup_mono W), ← σSup_eq_σSup_partialSup]
    exact ENNReal.lt_add_right (ν.measure_ne_top _) (ENNReal.ofReal_pos.mpr pos).ne'
  rw [ENNReal.iSup_add, lt_iSup_iff] at near
  obtain ⟨n, lt⟩ := near
  refine ⟨n, fun K d le => ENNReal.toReal_lt_of_lt_ofReal ?_⟩
  apply (ENNReal.add_lt_add_iff_left (ν.measure_ne_top (partialSup W n))).mp
  rw [← ν.map_sup_of_Disjoint d]
  exact (ν.mono (sup_le (partialSup_le_σSup _ _) le)).trans_lt lt

theorem small_sum {F G : B} {r : ℝ} (f : (ν F).toReal < r / 2)
    (g : (ν G).toReal < r / 2) : (ν (F ⊔ G)).toReal < r := by
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨ν.measure_ne_top _, ν.measure_ne_top _⟩) (ν.map_sup F G)).trans_lt ?_
  exact ENNReal.toReal_add_le.trans_lt ((add_lt_add f g).trans_eq (add_halves _))

theorem predict_bit (cover : CoversOutside b ν) (base : ClopenGenerated X)
    (A : Clopen B) {ε : ℝ} (pos : 0 < ε) :
    ∃ K : Clopen X, (ν (A ∆ liftBit b K).elt).toReal < ε := by
  obtain ⟨U, cov, small⟩ := cover A.compl _ (ENNReal.ofReal_pos.mpr (half_pos pos))
  obtain ⟨W, e⟩ := base U
  let V := fun i => b (W i).elt
  have eq : σSup V = b U := by unfold V; rw [← b.map_σSup, e]
  obtain ⟨n, ok⟩ := small_remainder ν V (half_pos pos)
  let K := seen W n
  have near : partialSup V n = b K.elt := by
    change _ = b (seen W n).elt
    clear ok K
    induction n with
    | zero => rw [partialSup_zero]; exact b.map_bot.symm
    | succ i ih =>
      rw [partialSup_succ, ih]
      exact (b.map_sup _ _).symm
  have sub : A.elt ≤ b U := A.isCompl'.left_le_iff.mpr
    (codisjoint_iff.mpr ((sup_comm _ _).trans cov))
  refine ⟨K, ?_⟩
  rw [symmDiff_eq]
  change (ν ((A.elt ⊓ b K.compl) ⊔ (b K.elt ⊓ A.compl))).toReal < ε
  apply small_sum
  · apply ok
    · rw [near]
      exact (liftBit b K).isCompl'.disjoint.mono_right inf_le_right
    exact inf_le_left.trans (sub.trans eq.ge)
  have le : b K.elt ≤ b U := near.ge.trans ((partialSup_le_σSup _ _).trans eq.le)
  rw [inf_comm]
  exact ENNReal.toReal_lt_of_lt_ofReal ((ν.mono (inf_le_inf_left _ le)).trans_lt small)

variable {μ : SigmaValuation X} [IsFiniteValuation μ] {fit : IsFitted X}
local notation "H" => Hull μ fit
local notation "J" => embed μ fit

theorem request_bit_eq {A C : H} (same : ∀ S : Observer μ fit,
    Solves (decideEvent A) S.val ↔ Solves (decideEvent C) S.val) :
    request fit (decideEvent A) = request fit (decideEvent C) := by
  obtain ⟨S, s⟩ := decision_observer A
  obtain ⟨T, t⟩ := decision_observer C
  refine le_antisymm ?_ ?_
  · rw [← t, request_le_iff, same, ← request_le_iff, t]
  rw [← s, request_le_iff, ← same, ← request_le_iff, s]

/-- Replacing a bit by its prediction error changes neither its
least observer nor any of the observers able to decide it. -/
theorem rare_decision (base : ClopenGenerated X) (A : H) {ε : ℝ} (pos : 0 < ε) :
    ∃ F : H, (mass μ fit F).toReal < ε ∧
      request fit (decideEvent A) = request fit (decideEvent F) := by
  obtain ⟨D, c⟩ := (hull_boolean fit).exists_isCompl A
  let C := Clopen.ofIsCompl c
  obtain ⟨K, small⟩ := predict_bit (hull_covers fit) base C pos
  refine ⟨_, small, request_bit_eq fun S => ?_⟩
  have fam := S.property.family fit
  exact (known_iff (A := C) fam).symm.trans
    ((known_error_iff fam (Known.old fam K)).symm.trans (known_iff fam))

/-- The sequence of questions is fixed independently of the
budget. Every minimal observer is obtainable at every positive budget. -/
theorem cheap_minima (basis : Certification.HasBasis X) (base : ClopenGenerated X)
    (incomplete : ¬ Function.Surjective J) :
    ∃ (U V : ℕ → Clopen X) (A C : H), (∀ i, (U i).elt ⊔ (V i).elt = ⊤) ∧
      (∀ W, (∀ i, W ≤ J (U i).elt ∨ W ≤ J (V i).elt) ↔ W ∈ either A C) ∧
      (∃ S T : Observer μ fit, minimalFor (binaryMenu A C) S ∧
        minimalFor (binaryMenu A C) T ∧ S ≠ T) ∧
      ∀ S : Observer μ fit, minimalFor (binaryMenu A C) S →
        ∀ ε : ℝ, 0 < ε → ∃ R : H, (mass μ fit R).toReal < ε ∧
          logic S = request fit (decideEvent R) := by
  obtain ⟨U, V, A, C, cover, eq, _, _, two, bit⟩ := clopen_minima basis base incomplete
  refine ⟨U, V, A, C, cover, eq, two, fun S m ε pos => ?_⟩
  obtain ⟨F, f⟩ := bit S m
  obtain ⟨R, small, e⟩ := rare_decision base F pos
  exact ⟨R, small, f.trans e⟩


end
end LocaleLean.Integration.EventTask
