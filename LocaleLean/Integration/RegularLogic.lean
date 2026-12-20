/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.SigmaFrame.RegularInterpolation
import LocaleLean.Integration.ObservableFamilies

/-! # Regular presentations of the coin lattice

In any regular σ-frame carrying a faithful finite valuation there is a
clopen between any two tests in the rather-below relation. Consequently
regularity and clopen generation coincide in this class. This removes
the zero-dimensionality assumption from the classification.
-/

namespace Random.IsFaithful
open LocaleLean.Integration SigmaFrame SigmaCompleteLattice SigmaValuation
variable {X : Type*} [SigmaFrame X] [IsRegularσFrame X]
  {μ : SigmaValuation X} [IsFiniteValuation μ]

private theorem halve (μ : SigmaValuation X) [IsFiniteValuation μ] {a b : X} (h : a ≺σ b) :
    ∃ p q : X, a ≤ p ∧ p ≺σ q ∧ q ≺σ b ∧
      (μ q).toReal - (μ p).toReal ≤ ((μ b).toReal - (μ a).toReal) / 2 := by
  obtain ⟨c, ac, cb⟩ := IsRegularσFrame.interpolates h
  obtain ⟨d, cd, db⟩ := IsRegularσFrame.interpolates cb
  by_cases le : (μ c).toReal - (μ a).toReal ≤ ((μ b).toReal - (μ a).toReal) / 2
  · exact ⟨a, c, le_rfl, ac, cb, le⟩
  exact ⟨c, d, ac.le_of_distrib, cd, db, by
    linarith [ENNReal.toReal_mono (μ.measure_ne_top _) (μ.mono db.le_of_distrib)]⟩

private theorem nested (μ : SigmaValuation X) [IsFiniteValuation μ] {a b : X} (h : a ≺σ b) :
    ∃ p q : ℕ → X, p 0 = a ∧ q 0 = b ∧ (∀ i j, p i ≤ q j) ∧
      (∀ i, q (i+1) ≺σ q i) ∧
      ∀ ε : ℝ, 0 < ε → ∃ i, (μ (q i)).toReal - (μ (p i)).toReal < ε := by
  let I := {s : X × X // s.1 ≺σ s.2}
  have step (s : I) : ∃ t : I, s.val.1 ≤ t.val.1 ∧ t.val.2 ≺σ s.val.2 ∧
      (μ t.val.2).toReal - (μ t.val.1).toReal ≤
        ((μ s.val.2).toReal - (μ s.val.1).toReal) / 2 := by
    obtain ⟨p, q, lp, pq, qb, small⟩ := halve μ s.property
    exact ⟨⟨(p, q), pq⟩, lp, qb, small⟩
  choose next pick using step
  let run : ℕ → I := Nat.rec ⟨(a,b), h⟩ fun _ => next
  let p (i : ℕ) := (run i).val.1
  let q (i : ℕ) := (run i).val.2
  have inc : Monotone p := monotone_nat_of_le_succ fun i => (pick (run i)).1
  have dec (i) : q (i+1) ≺σ q i := (pick (run i)).2.1
  have anti : Antitone q := antitone_nat_of_succ_le fun i => (dec i).le_of_distrib
  refine ⟨p, q, rfl, rfl, fun i j => ?_, dec, fun ε pos => ?_⟩
  · rcases Nat.le_total i j with le | le
    · exact (inc le).trans (run j).property.le_of_distrib
    exact (run i).property.le_of_distrib.trans (anti le)
  let gap (i) := (μ (q i)).toReal - (μ (p i)).toReal
  have bound (i) : gap i ≤ (1 / 2 : ℝ) ^ i * gap 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have small : gap (i + 1) ≤ gap i / 2 := (pick (run i)).2.2
      rw [pow_succ]
      linarith
  have tend := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)).mul_const (gap 0)
  rw [zero_mul] at tend
  obtain ⟨i, hi⟩ := (tend.eventually_lt_const pos).exists
  exact ⟨i, (bound i).trans_lt hi⟩

variable (faith : IsFaithful μ)
include faith

/-- A clopen interpolant. No countable basis or pointlessness is needed. -/
theorem clopen_between {a b : X} (h : a ≺σ b) :
    ∃ c : Clopen X, a ≤ c.elt ∧ c.elt ≤ b := by
  obtain ⟨p, q, hp, hq, cross, dec, small⟩ := nested μ h
  choose v dis full using dec
  let U := σSup p
  let V := σSup v
  have le (i) : U ≤ q i := σSup_le _ _ fun j => cross j i
  have zero : U ⊓ V = ⊥ := by
    unfold V
    rw [SigmaFrame.inf_σSup_eq]
    exact bot_unique (σSup_le _ _ fun i => (inf_le_inf_right _ (le (i+1))).trans (dis i).le)
  have top : U ⊔ V = ⊤ := by
    apply faith _ _ le_top
    apply le_antisymm (μ.le_map_top _)
    apply (ENNReal.toReal_le_toReal (μ.measure_ne_top _) (μ.measure_ne_top _)).mp
    apply le_of_forall_pos_le_add
    intro ε pos
    obtain ⟨i, hi⟩ := small ε pos
    have bound : (μ ⊤).toReal ≤ (μ (q i)).toReal + (μ (v i)).toReal := by
      rw [← ENNReal.toReal_add (μ.measure_ne_top _) (μ.measure_ne_top _)]
      apply ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨μ.measure_ne_top _, μ.measure_ne_top _⟩)
      exact (congrArg μ (full i)).ge.trans (μ.map_sup _ _)
    have eq : (μ U).toReal + (μ V).toReal = (μ (U ⊔ V)).toReal := by
      rw [← ENNReal.toReal_add (μ.measure_ne_top _) (μ.measure_ne_top _), μ.modular,
        zero, μ.map_bot, add_zero]
    linarith [ENNReal.toReal_mono (μ.measure_ne_top _) (μ.mono (le_σSup p i)),
      ENNReal.toReal_mono (μ.measure_ne_top _) (μ.mono (le_σSup v i))]
  exact ⟨⟨U, V, IsCompl.of_eq zero top⟩, hp.ge.trans (le_σSup p 0), (le 0).trans hq.le⟩

theorem clopen_generated : ClopenGenerated X := by
  intro a
  obtain ⟨f, inside, eq⟩ := IsRegularσFrame.exists_rather_below a
  choose c low high using fun i => faith.clopen_between (inside i)
  exact ⟨c, le_antisymm (σSup_le _ _ high) (eq.le.trans (σSup_le_σSup low))⟩

end Random.IsFaithful

namespace LocaleLean.Integration
open SigmaCompleteLattice
variable {Y : Type*} [SigmaFrame Y]

theorem ClopenGenerated.regular (g : ClopenGenerated Y) : IsRegularσFrame Y := by
  constructor
  intro a
  obtain ⟨f, h⟩ := g a
  refine ⟨fun i => (f i).elt, fun i => ⟨(f i).compl, (f i).isCompl'.inf_eq_bot,
    top_unique ((f i).isCompl'.sup_eq_top.ge.trans (sup_le_sup_right ?_ _))⟩, h.symm⟩
  exact (le_σSup (fun j => (f j).elt) i).trans h.le

theorem regular_iff_clopen {μ : SigmaValuation Y} [μ.IsFiniteValuation]
    (faith : Random.IsFaithful μ) : IsRegularσFrame Y ↔ ClopenGenerated Y :=
  ⟨fun _ => faith.clopen_generated, ClopenGenerated.regular⟩

end LocaleLean.Integration

theorem OrderIso.regularσFrame {X Y : Type*} [SigmaFrame X] [SigmaFrame Y] (e : X ≃o Y)
    (h : IsRegularσFrame X) : IsRegularσFrame Y := by
  constructor
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  obtain ⟨f, hf, eq⟩ := h.exists_rather_below x
  refine ⟨e ∘ f, fun i => ?_, (congrArg e eq).trans (e.map_σSup _)⟩
  obtain ⟨z, dis, full⟩ := hf i
  exact ⟨e z, by rw [Function.comp_apply, ← e.map_inf, dis, e.map_bot],
    by rw [← e.map_sup, full, e.map_top]⟩

namespace CantorSpace.NullPieces
open LocaleLean.Integration SigmaSublocale NoAlarm Observable
variable {Y : Type*} [SigmaFrame Y]
local notation "L" => SigmaSublocale RandomOpens

/-- An intrinsic characterization among logics presenting the same lattice.
No law, fittedness or absence of points needs to be assumed on Y. -/
theorem logic_iff (g : SigmaSublocale Y ≃o L) :
    Nonempty (RandomOpens ≃o Y) ↔ SigmaFrame.HasCountableBasis Y ∧ IsRegularσFrame Y := by
  constructor
  · rintro ⟨e⟩
    exact ⟨random_basis.image e.toSigmaFrameHom e.surjective,
      e.regularσFrame (ClopenGenerated.regular random_clopen_cover)⟩
  rintro ⟨b, reg⟩
  have faith := (randomValuation.along_faithful_iff random_fitted g
    IsRegularσFrame.fitted).mpr randomValuation_faithful
  exact (change_of_coordinates b faith.clopen_generated g).nonempty

/-- The unlabeled recognition theorem includes every countably based
regular presentation, whether or not a basis of clopens was supplied. -/
theorem regular_family [IsRegularσFrame Y] (b : SigmaFrame.HasCountableBasis Y)
    (t : Y → Order.BoundedJoinIdeal Piece) (h : Presentation t) : IsFamily (Set.range t) := by
  let g := (h.iso IsRegularσFrame.fitted).trans reconstruction.symm
  have faith := (randomValuation.along_faithful_iff random_fitted g
    IsRegularσFrame.fitted).mpr randomValuation_faithful
  exact h.family b faith.clopen_generated

end CantorSpace.NullPieces
