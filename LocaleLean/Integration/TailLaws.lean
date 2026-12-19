/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.BoundedPrice

/-! # From almost sure laws to local deadlines

For requirement k, A k N is the open reporting some violation after N.
No pointwise interpretation is needed. The sublocale of persistent
violations is null iff a single bounded display gives local deadlines for
all the requirements on a common increasing clopen cover.
-/

open scoped LocaleIntegral ENNReal
namespace LocaleLean.Integration.TailLaw
open SigmaCompleteLattice SigmaValuation Conditioning
open SigmaSublocale (IsFitted openSub openSub_mono)
noncomputable section
universe u v
variable {X : Type u} {Y : Type v} [SigmaFrame X] [SigmaFrame Y]

/-- Some requirement fails arbitrarily late. -/
def exception (A : ℕ → ℕ → X) : SigmaSublocale X :=
  SigmaSublocale.iSup fun k => SigmaSublocale.iInf fun N => openSub (A k N)

/-- Outside U every requirement has a deadline, possibly a different one. -/
def Off (A : ℕ → ℕ → X) (U : X) : Prop := ∀ k, ∃ N, A k N ≤ U

/-- V witnesses deadlines using the new tests. -/
def On (A : ℕ → ℕ → X) (b : X →σ Y) (V : Y) : Prop :=
  ∀ k, ∃ N, b (A k N) ⊓ V = ⊥

variable {A : ℕ → ℕ → X} {U V : X}

theorem Off.contains (h : Off A U) : exception A ≤ openSub U := by
  apply SigmaSublocale.iSup_le
  intro k
  obtain ⟨N, le⟩ := h k
  exact (SigmaSublocale.iInf_le _ N).trans (openSub_mono le)

theorem Off.inf (ha : ∀ k, Antitone (A k)) (h : Off A U) (g : Off A V) : Off A (U ⊓ V) := by
  intro k
  obtain ⟨i, hi⟩ := h k
  obtain ⟨j, hj⟩ := g k
  exact ⟨max i j, le_inf ((ha k (le_max_left _ _)).trans hi)
    ((ha k (le_max_right _ _)).trans hj)⟩

theorem Off.on (h : Off A U) {b : X →σ Y} {W : Y} (d : b U ⊓ W = ⊥) :
    On A b W := by
  intro k
  obtain ⟨i, hi⟩ := h k
  exact ⟨i, bot_unique ((inf_le_inf_right _ (b.monotone hi)).trans d.le)⟩

/-- Continuity from above on sublocales avoids assuming the intersection
of the opens is open. -/
theorem mass_decreasing (μ : SigmaValuation X) [IsFiniteValuation μ] (fit : IsFitted X)
    {D : ℕ → X} (h : Antitone D) :
    μ.outerSub (SigmaSublocale.iInf fun n => openSub (D n)) = ⨅ n, μ (D n) := by
  let g := fun n => openSub (D n)
  have hd : DirectedOn (· ≥ ·) (Set.range g) := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact ⟨_, Set.mem_range_self (max m n), openSub_mono (h (le_max_left _ _)),
      openSub_mono (h (le_max_right _ _))⟩
  have fin : μ.outerSub (g 0) < ⊤ := (μ.outerSub_le_top _).trans_lt (μ.measure_lt_top _)
  have eq := μ.outerSubValuation_isCocontinuousOnFinite fit (Set.range g) hd
    (Set.range_nonempty _) ⟨_, Set.mem_range_self 0, fin⟩
  unfold SigmaValuation.IsCocontinuousOn at eq
  rw [iInf_range] at eq
  rw [SigmaSublocale.iInf_eq_sInf]
  exact eq.trans (iInf_congr fun n => μ.outerSub_openSub (D n))

variable {μ : SigmaValuation X} [IsFiniteValuation μ] (fit : IsFitted X)
include fit in
/-- One exceptional open suffices for all accuracies. -/
theorem null_iff_off (ha : ∀ k, Antitone (A k)) :
    μ.outerSub (exception A) = 0 ↔
      ∀ ε : ℝ, 0 < ε → ∃ U, (μ U).toReal < ε ∧ Off A U := by
  constructor
  · intro hz ε he
    have sm (k : ℕ) (r : ℝ) (hr : 0 < r) : ∃ U, (μ U).toReal < r ∧ ∃ N, A k N ≤ U := by
      have lt : (⨅ n, μ (A k n)) < ENNReal.ofReal r := by
        rw [← mass_decreasing μ fit (ha k)]
        exact (μ.outerSub_mono (SigmaSublocale.le_iSup _ k)).trans_lt
          (hz.trans_lt (ENNReal.ofReal_pos.mpr hr))
      obtain ⟨n, hn⟩ := iInf_lt_iff.mp lt
      exact ⟨A k n, ENNReal.toReal_lt_of_lt_ofReal hn, n, le_rfl⟩
    obtain ⟨U, hu, good⟩ := ObservationFiltration.small_union (μ := μ) he
      (fun k V => ∃ N, A k N ≤ V) sm
    refine ⟨U, hu, fun k => ?_⟩
    obtain ⟨_, le, N, hn⟩ := good k
    exact ⟨N, hn.trans le⟩
  · intro h
    by_contra bad
    have fin := ne_top_of_le_ne_top (μ.measure_ne_top ⊤) (μ.outerSub_le_top (exception A))
    obtain ⟨U, small, good⟩ := h _ (ENNReal.toReal_pos bad fin)
    exact small.not_ge (ENNReal.toReal_mono (μ.measure_ne_top U)
      (μ.outerSub_le_of_le good.contains))

/-- Deadlines on an open cover eliminate the whole exceptional sublocale.
One cannot distribute an arbitrary inverse image over a join of sublocales.
Instead cut the original exception down by one old open per patch. -/
theorem remove_of_cover {b : X →σ Y} {W : ℕ → Y} (cover : σSup W = ⊤)
    (stable : ∀ n, On A b (W n)) :
    SigmaSublocale.pullback b (exception A) = ⊥ := by
  choose N h using fun n k => stable n k
  let U := fun n => σSup fun k => A k (N n k)
  have off (n) : Off A (U n) := fun k => ⟨N n k, le_σSup (fun j => A j (N n j)) k⟩
  refine pullback_eq_bot_of_cover b cover (fun n => (off n).contains) (fun n => ?_)
  unfold U
  rw [SigmaFrameHom.map_σSup, SigmaFrame.σSup_inf_eq]
  exact bot_unique (σSup_le _ _ fun k => (h n k).le)

/-- Local deadlines on an increasing clopen cover with explicit
probability budgets. The same display serves all accuracies. -/
theorem null_iff_deadlines (ha : ∀ k, Antitone (A k)) :
    μ.outerSub (exception A) = 0 ↔
      ∃ (f : 𝓛₊ X) (hf : f ≤ 1) (U : ℕ → X) (W : ℕ → Space fit (boundedPrice μ f hf)),
        Antitone U ∧ Monotone W ∧ σSup W = ⊤ ∧
        ∀ n, IsCompl (base fit (boundedPrice μ f hf) (U n)) (W n) ∧
          (μ (U n)).toReal < 1 / (n + 1 : ℝ) ∧ On A (base fit (boundedPrice μ f hf)) (W n) := by
  constructor
  · intro hz
    obtain ⟨f, hf, U, W, a, m, c, good⟩ := bounded_cover fit
      (fun _ _ => Off.inf ha) ((null_iff_off fit ha).mp hz)
    exact ⟨f, hf, U, W, a, m, c, fun n =>
      ⟨(good n).1, (good n).2.1, (good n).2.2.on (good n).1.inf_eq_bot⟩⟩
  · rintro ⟨f, hf, U, W, _, _, c, good⟩
    exact (null_iff_bounded_price fit _).mpr
      ⟨f, hf, remove_of_cover c (fun n => (good n).2.2)⟩

end
end LocaleLean.Integration.TailLaw
