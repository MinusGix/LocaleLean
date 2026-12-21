/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.IdealPromotion
import LocaleLean.Integration.TaskObservers

/-! # The precise obstruction to promotion after restriction

There is one sequence of increasing covers of D that confines every
common certificate to the old open part of D ∪ int(Dᶜ). If promotion
holds at the top, that open supports common local certificates for
every such sequence. This gives local closedness as the exact criterion.
-/

namespace LocaleLean.Integration.EventTask
open SigmaCompleteLattice SigmaValuation Conditioning TailLaw ReportFamily
open SigmaSublocale (IsFitted)
noncomputable section
universe u

variable {X B : Type u} [SigmaFrame X] [SigmaFrame B] {b : X →σ B}

/-- How much of the ambient space can be covered by old reports
supporting common deadlines on their intersections with D? -/
def IncreasingOn (b : X →σ B) (D F : B) : Prop :=
  ∀ U : ℕ → ℕ → X, (∀ k, Monotone (U k)) → (∀ k, D ≤ b (σSup (U k))) →
    ∃ W : ℕ → X, F ≤ b (σSup W) ∧ ∀ i k, ∃ n, b (W i) ⊓ D ≤ b (U k n)

theorem IncreasingAt.on_patch [IsRegularσFrame X] (h : IncreasingAt b ⊤)
    {D F : B} {R K : X} (cov : F ≤ b R) (sub : b R ≤ D ⊔ b K)
    (dis : D ⊓ b K = ⊥) : IncreasingOn b D F := by
  intro U mono cover
  obtain ⟨W, below, eq⟩ := IsRegularσFrame.exists_rather_below R
  unfold RatherBelow at below
  choose Z sep full using below
  let f (i k n : ℕ) := U k n ⊔ K ⊔ Z i
  have all (i k) : ⊤ ≤ b (σSup (f i k)) := by
    unfold f
    rw [← σSup_sup_eq, ← σSup_sup_eq, b.map_sup, b.map_sup]
    have e : b R ⊔ b (Z i) = ⊤ := by rw [← b.map_sup, full, b.map_top]
    exact e.ge.trans (sup_le_sup_right (sub.trans (sup_le_sup_right (cover k) _)) _)
  choose V c ok using fun i => h (f i) (fun k _ _ le =>
    sup_le_sup_right (sup_le_sup_right (mono k le) _) _) (all i)
  let g (i j : ℕ) := W i ⊓ V i j
  refine ⟨fun n => g n.unpair.1 n.unpair.2, ?_, fun m k => ?_⟩
  · rw [flatten g, b.map_σSup]
    refine cov.trans ?_
    rw [eq, b.map_σSup]
    apply σSup_le_σSup
    intro i
    unfold g
    rw [← SigmaFrame.inf_σSup_eq, b.map_inf, top_unique (c i), inf_top_eq]
  let i := m.unpair.1
  let j := m.unpair.2
  obtain ⟨n, le⟩ := ok i j k
  dsimp only [g]
  refine ⟨n, ?_⟩
  rw [b.map_inf]
  have z : Disjoint (b (W i)) (b (Z i)) := by
    rw [disjoint_iff, ← b.map_inf, sep, b.map_bot]
  rw [inf_top_eq, show f i k n = U k n ⊔ K ⊔ Z i from rfl, b.map_sup, b.map_sup] at le
  apply Disjoint.left_le_of_le_sup_right _ ((disjoint_iff.mpr dis).mono_left inf_le_right)
  exact Disjoint.left_le_of_le_sup_right ((inf_le_left.trans inf_le_right).trans le)
    (z.mono_left (inf_le_left.trans inf_le_left))

variable {μ : SigmaValuation X} [IsFiniteValuation μ] {fit : IsFitted X}
local notation "H" => Hull μ fit
local notation "J" => embed μ fit
local notation "I" => oldInterior μ fit

variable {D E F : Hull μ fit}

/-- Local closedness of D is equivalent to the openness of the
canonical neighbourhood obtained by adding the open exterior. -/
theorem locallyClosed_iff (c : IsCompl D E) :
    SimpleExtension.LocallyClosed J D ↔ D ≤ (I).box (D ⊔ (I).box E) := by
  constructor
  · rintro ⟨R, K, eq, sep⟩
    have le : J K ≤ (I).box E := old_le (Set.mem_range_self K) (c.disjoint_left_iff.mp
      (disjoint_iff.mpr sep).symm)
    exact (le_sup_left.trans eq.ge).trans
      (old_le (Set.mem_range_self R) (eq.le.trans (sup_le_sup_left le _)))
  intro h
  obtain ⟨R, r⟩ := old_report (D ⊔ (I).box E)
  obtain ⟨K, k⟩ := old_report E
  refine ⟨R ⊔ K, K, ?_, ?_⟩
  · rw [(J).map_sup, r, k]
    exact le_antisymm (sup_le ((I).le _) le_sup_right) (sup_le_sup_right h _)
  rw [k]
  exact (c.disjoint.mono_right ((I).le E)).eq_bot

theorem all_locallyClosed_iff :
    (∀ D, SimpleExtension.LocallyClosed J D) ↔ Submaximal μ fit := by
  constructor
  · intro h E D c zero
    have le := (locallyClosed_iff c.symm).mp (h D)
    rw [zero, sup_bot_eq] at le
    exact old_fixed.mp (le_antisymm ((I).le _) le)
  intro h D
  obtain ⟨E, c⟩ := (hull_boolean fit).exists_isCompl D
  obtain ⟨G, g⟩ := (hull_boolean fit).exists_isCompl ((I).box E)
  have empty : (I).box (E ⊓ G) = ⊥ := by
    rw [(I).inf]
    exact bot_unique ((inf_le_inf_left _ ((I).le G)).trans g.inf_eq_bot.le)
  have mem := h _ _ (c.symm.inf_sup g.symm) empty
  exact (locallyClosed_iff c).mpr (le_sup_left.trans (old_fixed.mpr mem).ge)

variable [IsRegularσFrame X]

/-- The single sequence detecting every part of the relative obstruction.
Exhaust the open complements of a closed decomposition of the exterior.
A common certificate forces the entire exterior on that report to be open. -/
theorem shrinking_test (c : IsCompl D E) :
    ∃ U : ℕ → ℕ → X, (∀ k, Monotone (U k)) ∧ (∀ k, D ≤ J (σSup (U k))) ∧
      ∀ V : X, (∀ k, ∃ n, J V ⊓ D ≤ J (U k n)) →
        J V ≤ (I).box (D ⊔ (I).box E) := by
  obtain ⟨R, L, pair, eq⟩ := (hull_covers fit).normal_form
    (faithful μ fit) (complemented μ fit) E
  choose W below exhaust using fun k => IsRegularσFrame.exists_rather_below (R k)
  refine ⟨fun k => partialSup (W k), fun k => partialSup_mono _, fun k => ?_, fun V ok => ?_⟩
  · rw [← σSup_eq_σSup_partialSup, ← exhaust k]
    exact (pair k).disjoint_right_iff.mp (c.disjoint.mono_right
      ((le_σSup L k).trans eq.le))
  apply old_le (Set.mem_range_self V)
  rw [sup_comm, c.symm.le_sup_right_iff_inf_left_le]
  conv_lhs => rw [← eq, SigmaFrame.inf_σSup_eq]
  apply σSup_le
  intro k
  obtain ⟨n, le⟩ := ok k
  have rb : RatherBelow (partialSup (W k) n) (R k) := by
    clear le
    induction n with
    | zero => rw [partialSup_zero]; exact .bot
    | succ n ih =>
      rw [partialSup_succ]
      simpa only [sup_idem] using (below k n).sup_congr ih
  obtain ⟨Z, sep, full⟩ := rb
  have sub : L k ≤ J Z := by
    have h : L k ≤ J Z ⊔ J (R k) := by rw [sup_comm, ← (J).map_sup, full, (J).map_top]; exact le_top
    exact Disjoint.left_le_of_le_sup_right h (pair k).symm.disjoint
  refine (inf_le_inf_left (J V) sub).trans (old_le ⟨V ⊓ Z, (J).map_inf _ _⟩ ?_)
  apply c.disjoint_left_iff.mp
  rw [disjoint_iff, inf_right_comm]
  exact bot_unique ((inf_le_inf_right (J Z) le).trans
    (by rw [← (J).map_inf, sep, (J).map_bot]))

theorem IncreasingOn.le (c : IsCompl D E) (h : IncreasingOn J D F) :
    F ≤ (I).box (D ⊔ (I).box E) := by
  obtain ⟨U, mono, cov, test⟩ := shrinking_test c
  obtain ⟨V, cover, ok⟩ := h U mono cov
  rw [(J).map_σSup] at cover
  exact cover.trans (σSup_le _ _ fun i => test _ (ok i))

theorem IncreasingAt.locallyClosed (h : IncreasingAt J D) :
    SimpleExtension.LocallyClosed J D := by
  obtain ⟨E, c⟩ := (hull_boolean fit).exists_isCompl D
  exact (locallyClosed_iff c).mpr (IncreasingOn.le c h)

/-- The largest region covered by certificates for every sequence,
assuming promotion for covers of the whole space. -/
theorem increasingOn_iff (global : IncreasingAt J ⊤) (c : IsCompl D E) :
    IncreasingOn J D F ↔ F ≤ (I).box (D ⊔ (I).box E) := by
  refine ⟨IncreasingOn.le c, fun le => ?_⟩
  obtain ⟨R, r⟩ := old_report (D ⊔ (I).box E)
  obtain ⟨K, k⟩ := old_report E
  exact global.on_patch (R := R) (K := K) (le.trans r.ge)
    (by rw [r, k]; exact (I).le _) (by
      rw [k]; exact (c.disjoint.mono_right ((I).le E)).eq_bot)

theorem relative_iff (global : IdealPromotionAt J ⊤) :
    IdealPromotionAt J D ↔ SimpleExtension.LocallyClosed J D := by
  obtain ⟨E, c⟩ := (hull_boolean fit).exists_isCompl D
  rw [idealPromotion_iff, locallyClosed_iff c]
  exact increasingOn_iff (idealPromotion_iff.mp global) c

theorem relative_iff_prices (global : IdealPromotionAt J ⊤) :
    IdealPromotionAt J D ↔ PriceGenerated fit (SimpleExtension.reports J D) :=
  (relative_iff global).trans (SimpleExtension.prices_iff fit D).symm

theorem relative_iff_induced (global : IdealPromotionAt J ⊤) (c : IsCompl D E) :
    IdealPromotionAt J D ↔ Induced fit (SimpleExtension.reports J E) :=
  (relative_iff global).trans (SimpleExtension.induced_iff fit c.symm).symm

/-- Passing from promotion at the top to promotion after every
restriction costs exactly submaximality. -/
theorem ideal_meets_regular_iff :
    (∀ P : ℕ → Order.Ideal H, taskNucleus J (⨅ i, (P i).toLowerSet) =
      ⨅ i, taskNucleus J (P i).toLowerSet) ↔ IdealPromotionAt J ⊤ ∧ Submaximal μ fit := by
  rw [ideal_meets_iff, ← all_locallyClosed_iff]
  exact ⟨fun h => ⟨h ⊤, fun D => (relative_iff (h ⊤)).mp (h D)⟩,
    fun h D => (relative_iff h.1).mpr (h.2 D)⟩

end
end LocaleLean.Integration.EventTask
