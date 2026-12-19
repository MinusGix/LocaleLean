/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.DecisionCore

/-! # A clopen cut inside a measured scale

In a σ-frame with a faithful finite valuation every completely-below
pair admits an intermediate clopen. Successive interpolations halve
the variation of the valuation on a nested pair. The limiting cut and
its open opposite cover by faithfulness.

Consequently all cozero reports of a measured observer are countable
joins of decisions. A faithful regular observer is zero-dimensional.
-/

namespace LocaleLean.Integration
open SigmaCompleteLattice SigmaValuation Conditioning ReportFamily
open SigmaSublocale (IsFitted)
noncomputable section
universe u v

namespace MeasuredCut
variable {X : Type u} [SigmaFrame X] (μ : SigmaValuation X) [IsFiniteValuation μ]
local notation "m" => fun U => ENNReal.toReal (μ U)

private structure Pair (X : Type u) [SigmaFrame X] where
  l : X
  r : X
  rel : CompletelyBelow l r

private theorem mono : Monotone (fun U => (μ U).toReal) :=
  fun _ _ le => ENNReal.toReal_mono (μ.measure_ne_top _) (μ.mono le)

private theorem advance (p : Pair X) :
    ∃ t : Pair X, CompletelyBelow p.l t.l ∧ CompletelyBelow t.r p.r ∧
      2 * ((m) t.r - (m) t.l) ≤ (m) p.r - (m) p.l := by
  obtain ⟨q, lq, qr⟩ := p.rel.interpolates
  obtain ⟨x, lx, xq⟩ := lq.interpolates
  obtain ⟨y, qy, yr⟩ := qr.interpolates
  by_cases small : 2 * ((m) q - (m) x) ≤ (m) p.r - (m) p.l
  · exact ⟨⟨x, q, xq⟩, lx, qr, small⟩
  refine ⟨⟨q, y, qy⟩, lq, yr, ?_⟩
  change 2 * ((m) y - (m) q) ≤ _
  linarith only [small, mono μ lx.le, mono μ yr.le]

theorem cut {a b : X} (h : CompletelyBelow a b) :
    ∃ U V : X, a ≤ U ∧ U ≤ b ∧ Disjoint U V ∧ μ (U ⊔ V) = μ ⊤ := by
  choose next step using advance μ
  let p : ℕ → Pair X := Nat.rec ⟨a, b, h⟩ (fun _ => next)
  have lower : Monotone (fun i => (p i).l) :=
    monotone_nat_of_le_succ fun n => (step (p n)).1.le
  have upper : Antitone (fun i => (p i).r) :=
    antitone_nat_of_succ_le fun n => (step (p n)).2.1.le
  have nested (i j : ℕ) : (p i).l ≤ (p j).r :=
    (lower (le_max_left i j)).trans
      ((p (max i j)).rel.le.trans (upper (le_max_right i j)))
  choose W off top using fun i => (step (p i)).2.1.ratherBelow
  let U := σSup fun i => (p i).l
  let V := σSup W
  refine ⟨U, V, le_σSup (fun i => (p i).l) 0, σSup_le _ _ (fun i => nested i 0), ?_, ?_⟩
  · rw [disjoint_iff, show V = σSup W from rfl, SigmaFrame.inf_σSup_eq]
    apply bot_unique
    apply σSup_le
    intro i
    exact (inf_le_inf_right _ (σSup_le _ _ fun j => nested j (i+1))).trans (off i).le
  let gap (i : ℕ) := (m) (p i).r - (m) (p i).l
  let d := (m) ⊤ - (m) (U ⊔ V)
  have test (i : ℕ) : d ≤ gap i := by
    have cost := μ.map_sup (p i).r (W i)
    rw [top i] at cost
    have h1 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨μ.measure_ne_top _, μ.measure_ne_top _⟩) cost
    rw [ENNReal.toReal_add (μ.measure_ne_top _) (μ.measure_ne_top _)] at h1
    have h2 := mono μ (show (p i).l ⊔ W i ≤ U ⊔ V from
      sup_le_sup (le_σSup (fun j => (p j).l) i) (le_σSup W i))
    have dis := (disjoint_iff.mpr (off i)).mono_left (nested i (i+1))
    dsimp only at h2
    rw [μ.map_sup_of_Disjoint dis, ENNReal.toReal_add (μ.measure_ne_top _)
      (μ.measure_ne_top _)] at h2
    unfold d gap
    linarith only [h1, h2]
  have linear (i : ℕ) : (i : ℝ) * d + gap i ≤ gap 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have half : 2 * gap (i+1) ≤ gap i := (step (p i)).2.2
      rw [Nat.cast_succ]
      linarith only [ih, half, test (i+1)]
  apply le_antisymm (μ.le_map_top _)
  apply (ENNReal.toReal_le_toReal (μ.measure_ne_top _) (μ.measure_ne_top _)).mp
  by_contra! bad
  have pos : 0 < d := sub_pos.mpr bad
  obtain ⟨n, gt⟩ := exists_nat_gt (gap 0 / d)
  linarith only [linear n, test n, pos, (div_lt_iff₀ pos).mp gt]

variable {μ}

theorem between (faith : Random.IsFaithful μ) {a b : X} (h : CompletelyBelow a b) :
    ∃ U : Clopen X, a ≤ U.elt ∧ U.elt ≤ b := by
  obtain ⟨U, V, le, sub, dis, full⟩ := cut μ h
  exact ⟨⟨U, V, dis, codisjoint_iff.mpr (faith _ _ le_top full)⟩, le, sub⟩

theorem cozero (faith : Random.IsFaithful μ) {b : X} (h : IsCozero b) :
    ∃ C : ℕ → Clopen X, σSup (fun n => (C n).elt) = b := by
  obtain ⟨f, rel, eq⟩ := h
  choose C le sub using fun n => between faith (rel n)
  exact ⟨C, le_antisymm (σSup_le _ _ sub) (eq.le.trans (σSup_le_σSup le))⟩

theorem regular [IsRegularσFrame X] (faith : Random.IsFaithful μ) : ClopenGenerated X :=
  fun b => cozero faith (IsRegularσFrame.cozero b)

theorem image {B : Type v} [SigmaFrame B] {ν : SigmaValuation B} [IsFiniteValuation ν]
    (faith : Random.IsFaithful ν) (i : X →σ B) {b : X} (cz : IsCozero b) :
    i b ∈ joins (twoSided (Set.range i)) := by
  obtain ⟨f, rel, eq⟩ := cz
  let ρ : SigmaValuation X := {
    toFun := fun V => ν (i V)
    map_bot' := by rw [i.map_bot, ν.map_bot]
    monotone' := ν.mono.comp i.monotone
    modular' := fun U V => by rw [i.map_sup, i.map_inf, ν.modular]
    σcontinuous' := fun f hf => by rw [i.map_σSup]; exact ν.σcontinuous (i.monotone.comp hf) }
  have : IsFiniteValuation ρ := ⟨ν.measure_ne_top _⟩
  choose U V le sub dis full using fun n => cut ρ (rel n)
  refine ⟨fun n => i (U n), fun n => ⟨Set.mem_range_self _, i (V n),
    Set.mem_range_self _, IsCompl.of_eq ?_ ?_⟩, ?_⟩
  · rw [← i.map_inf, (dis n).eq_bot, i.map_bot]
  · rw [← i.map_sup]
    apply faith _ _ le_top
    have e : ν (i (U n ⊔ V n)) = ν (i ⊤) := full n
    rwa [i.map_top] at e
  rw [← i.map_σSup]
  exact congrArg i (le_antisymm (σSup_le _ _ sub) (eq.le.trans (σSup_le_σSup le)))

end MeasuredCut

variable {X : Type u} [SigmaFrame X] {μ : SigmaValuation X}
  [IsFiniteValuation μ] (fit : IsFitted X) {S : Set (Hull μ fit)}
local notation "H" => Hull μ fit
local notation "J" => embed μ fit

/-- Every continuous price test is a countable union of decisions
using only the price itself. -/
theorem decisions_of_continuous (f : Reals.C H) (W : Reals) :
    f W ∈ joins (twoSided (Set.range f)) :=
  MeasuredCut.image (faithful μ fit) f (CozeroScale.reals W)

theorem priceCore_eq_decisionCore (s : ReportFamily J S) :
    priceCore fit S = decisionCore J S := by
  apply le_antisymm _ (decisionCore_le_priceCore fit s)
  apply priceReports_le fit (decisionCore_family _ _)
  intro x W
  obtain ⟨f, both, eq⟩ := decisions_of_continuous fit (price fit x.val) W
  rw [← eq]
  apply (decisionCore_family _ _).join
  intro i
  obtain ⟨⟨V, e⟩, A, ⟨D, rfl⟩, c⟩ := both i
  exact decisionCore_mem _ _ (e ▸ x.property.2 V) (x.property.2 D) c

theorem prices_iff_decisions :
    PriceGenerated fit S ↔ DecisionGenerated J S := by
  refine ⟨fun h => ?_, fun h => h.prices fit⟩
  have s := (h.refinement fit).family fit
  exact ⟨s, ((priceGenerated_iff fit s).mp h).le.trans (priceCore_eq_decisionCore fit s).le⟩

end
end LocaleLean.Integration
