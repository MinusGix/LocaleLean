/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.TailLaws
import LocaleLean.Integration.CountablePrices
import LocaleLean.Congruence.Frame

/-! # When is a deadline locally available?

Consider the open U that an alarm ever rings and the clopens C n that it
has rung by stage n. The late-alarm opens U ∧ ¬C n have empty intersection
as sublocales. A cover certifying local deadlines exists exactly when U is
decidable. On clopen-generated bases these examples test full conditioning.
-/

open scoped LocaleIntegral ENNReal
namespace LocaleLean.Integration.TailLaw
open SigmaCompleteLattice SigmaValuation Conditioning
open SigmaSublocale (IsFitted openSub openSub_mono closedSub)
noncomputable section
universe u
variable {X Y : Type u} [SigmaFrame X] [SigmaFrame Y]

/-- Local certificates of a last possible violation, using the tests in Y. -/
def Deadlines (b : X →σ Y) (D : ℕ → X) : Prop :=
  ∃ W : ℕ → Y, σSup W = ⊤ ∧ ∀ i, ∃ n, b (D n) ⊓ W i = ⊥

/-- The alarm will ring and has not rung by n. -/
def late (U : X) (C : ℕ → Clopen X) (n : ℕ) : X := U ⊓ (C n).compl

variable {U : X} {C : ℕ → Clopen X}

theorem late_antitone (U : X) (m : Monotone C) : Antitone (late U C) :=
  fun i j h => inf_le_inf_left _ ((C i).isCompl'.Antitone (C j).isCompl' (m h))

/-- It is inconsistent to require a first ring, yet to require it after
every stage. This uses no probability hypothesis. -/
theorem late_empty (h : σSup (fun n => (C n).elt) = U) :
    (SigmaSublocale.iInf fun n => openSub (late U C n)) = ⊥ := by
  let Z := SigmaSublocale.iInf fun n => openSub (late U C n)
  have le (n) : Z ≤ openSub (late U C n) := SigmaSublocale.iInf_le _ n
  have a : Z ≤ openSub U := (le 0).trans (openSub_mono inf_le_left)
  have c : Z ≤ closedSub U := by
    rw [← h]
    apply SigmaSublocale.le_closedSub_σSup
    intro n
    refine (le n).trans ((openSub_isCompl_closedSub _).le_right_iff.mpr ?_)
    rw [disjoint_iff, ← SigmaSublocale.openSub_inf, late, inf_assoc,
      (C n).isCompl'.symm.inf_eq_bot, inf_bot_eq, SigmaSublocale.openSub_bot]
  exact bot_unique ((le_inf a c).trans (SigmaSublocale.openSub_inf_closedSub_eq_bot U).le)

/-- Every piece of a deadline cover decides the alarm by a finite stage.
Conversely the quiet open and the finite ringing tests give a cover. -/
theorem deadlines_iff_complement (b : X →σ Y) (h : σSup (fun n => (C n).elt) = U) :
    Deadlines b (late U C) ↔ IsComplemented (b U) := by
  constructor
  · rintro ⟨W, cover, cert⟩
    choose N d using cert
    let Q := fun i => W i ⊓ b (C (N i)).compl
    refine ⟨σSup Q, IsCompl.of_eq ?_ ?_⟩
    · rw [SigmaFrame.inf_σSup_eq]
      apply bot_unique
      apply σSup_le
      intro i
      unfold Q
      rw [inf_comm (W i), ← inf_assoc, ← b.map_inf]
      exact (d i).le
    · apply top_unique
      rw [← cover]
      apply σSup_le
      intro i
      have c := ((C (N i)).map b).isCompl'
      have e : W i = W i ⊓ (b (C (N i)).elt ⊔ b (C (N i)).compl) := by
        rw [show b (C (N i)).elt ⊔ b (C (N i)).compl = ⊤ from c.sup_eq_top, inf_top_eq]
      rw [e, inf_sup_left]
      refine sup_le_sup (inf_le_right.trans (b.monotone ?_)) (le_σSup Q i)
      exact (le_σSup (fun n => (C n).elt) (N i)).trans h.le
  · rintro ⟨Q, hc⟩
    refine ⟨fun n => b (C n).elt ⊔ Q, ?_, fun n => ⟨n, ?_⟩⟩
    · rw [← σSup_sup_eq, ← b.map_σSup, h, hc.sup_eq_top]
    · rw [late, b.map_inf, inf_sup_left, inf_assoc, show b (C n).compl ⊓ b (C n).elt = ⊥
        from ((C n).map b).isCompl'.symm.inf_eq_bot, inf_bot_eq, bot_sup_eq]
      exact (hc.disjoint.mono_left inf_le_left).eq_bot

/-- Collect the first n reports into a single clopen. -/
theorem increasing_clopens (gen : ClopenGenerated X) (U : X) :
    ∃ C : ℕ → Clopen X, Monotone C ∧ σSup (fun n => (C n).elt) = U := by
  obtain ⟨D, h⟩ := gen U
  let C : ℕ → Clopen X := Nat.rec ⊥ fun n t => D n ⊔ t
  have e (n) : (C n).elt = partialSup (fun i => (D i).elt) n := by
    induction n with
    | zero => rw [partialSup_zero]; rfl
    | succ n ih => rw [partialSup_succ, ← ih]; rfl
  refine ⟨C, ?_, ?_⟩
  · intro i j l
    change (C i).elt ≤ (C j).elt
    rw [e, e]
    exact partialSup_mono _ l
  · simp_rw [e]
    rwa [← σSup_eq_σSup_partialSup]

variable {μ : SigmaValuation X} [IsFiniteValuation μ] (fit : IsFitted X)
  {ι : Type*} (s : ι → L¹ₗ μ)

/-- Fullness can be tested solely on tail laws whose exceptional
sublocale was already empty before any refinement. -/
theorem full_iff_empty_deadlines (gen : ClopenGenerated X) :
    Function.Bijective (incl fit s) ↔
      ∀ D : ℕ → X, Antitone D → (SigmaSublocale.iInf fun n => openSub (D n)) = ⊥ →
        Deadlines (base fit s) D := by
  rw [incl_bijective_iff]
  constructor
  · intro dec D anti e
    have hz := mass_decreasing μ fit anti
    rw [e, outerSub_bot] at hz
    have small (i : ℕ) : ∃ n, (μ (D n)).toReal < 1 / (i + 1 : ℝ) := by
      have lt := hz.symm.trans_lt (ENNReal.ofReal_pos.mpr
        (show 0 < 1 / (i + 1 : ℝ) by positivity))
      obtain ⟨n, hn⟩ := iInf_lt_iff.mp lt
      exact ⟨n, ENNReal.toReal_lt_of_lt_ofReal hn⟩
    choose N h using small
    obtain ⟨V, cover, hc⟩ := cover_complements (law_faithful fit s) _ (law_base fit s)
      (U := fun n => D (N n)) h (fun n => dec _)
    exact ⟨V, cover, fun i => ⟨N i, (hc i).inf_eq_bot⟩⟩
  · intro all U
    obtain ⟨C, m, h⟩ := increasing_clopens gen U
    exact (deadlines_iff_complement _ h).mp (all _ (late_antitone U m) (late_empty h))

end
end LocaleLean.Integration.TailLaw

namespace CantorSpace.CountablePrices
open LocaleLean.Integration LocaleLean.Integration.Conditioning
open LocaleLean.Integration.TailLaw SigmaCompleteLattice NoAlarm
open SigmaSublocale (openSub)
noncomputable section
variable {ι : Type*} (s : ι → L¹ₗ randomValuation)

/-- Every countable display family misses a local deadline for some alarm
with no persistent late ringing, even as a sublocale. -/
theorem empty_without_deadlines [Countable ι] :
    ∃ D : ℕ → RandomOpens, Antitone D ∧
      (SigmaSublocale.iInf fun n => openSub (D n)) = ⊥ ∧ ¬ Deadlines (base random_fitted s) D := by
  by_contra! bad
  exact countable_never_full s
    ((full_iff_empty_deadlines random_fitted s random_clopen_cover).mpr bad)

end
end CantorSpace.CountablePrices
