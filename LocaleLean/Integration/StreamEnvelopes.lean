/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.NullMarks

/-! # Countable stream descriptions of null regions

A countable family of ordinary open tests has the expected order
comparison with another open, even after passage to the pointless
random quotient. The auxiliary witness is a classical stream and is
not a point of the random locale.
-/

namespace CantorSpace.NullPieces
open Filter MeasureTheory TopologicalSpace LocaleLean.Integration
open SigmaSublocale SigmaCompleteLattice
open scoped ENNReal
noncomputable section
local notation "Ω" => ℕ → Bool
local notation "V" => Opens Ω
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale X
local notation "m" => cantorMeasure
local notation "μ" => randomValuation

/-- A clopen in the σ-frame of Cantor opens is closed as a set. -/
theorem closed_elt (c : Clopen V) : IsClosed (c.elt : Set Ω) := by
  have eq : (c.elt : Set Ω)ᶜ = (c.compl : Set Ω) := by
    ext x
    constructor
    · intro hx
      have h : x ∈ c.elt ⊔ c.compl := by rw [c.isCompl'.sup_eq_top]; trivial
      exact (show x ∈ c.elt ∨ x ∈ c.compl from h).resolve_left hx
    intro hx he
    have h : x ∈ c.elt ⊓ c.compl := ⟨he, hx⟩
    rw [c.isCompl'.inf_eq_bot] at h
    exact h
  rw [← isOpen_compl_iff, eq]
  exact c.compl.isOpen

/-- A failure of a countable implication after quotienting gives
an actual stream witnessing failure before quotienting. -/
theorem stream_witness {Y : L} (U : ℕ → V) (v : V)
    (inside : ∀ i, Y ≤ openSub (randomMap (U i)))
    (miss : ¬ Y ≤ openSub (randomMap v)) :
    ∃ x : Ω, (∀ i, x ∈ U i) ∧ x ∉ v := by
  let live (c : Clopen V) := ¬ Y ⊓ openSub (randomMap c.elt) ≤ openSub (randomMap v)
  have start : live ⊤ := by
    change ¬ Y ⊓ openSub (randomMap ⊤) ≤ openSub (randomMap v)
    rwa [randomMap.map_top, openSub_top, inf_top_eq]
  have step (n : ℕ) (c : {c // live c}) :
      ∃ d : {d // live d}, d.val.elt ≤ c.val.elt ⊓ U n := by
    obtain ⟨D, cov⟩ := cantor_clopen_cover (c.val.elt ⊓ U n)
    have ex : ∃ i, live (D i) := by
      by_contra! bad
      apply c.property
      rw [← inf_eq_left.mpr (inside n), inf_right_comm, inf_assoc, ← openSub_inf,
        ← randomMap.map_inf, ← cov, randomMap.map_σSup, inf_openSub_σSup]
      apply SigmaSublocale.iSup_le
      exact fun i => not_not.mp (bad i)
    obtain ⟨i, hi⟩ := ex
    exact ⟨⟨D i,hi⟩, (le_σSup (fun j => (D j).elt) i).trans cov.le⟩
  choose next le using step
  let c : ℕ → {c // live c} := Nat.rec ⟨⊤,start⟩ next
  let F (i : ℕ) := ((c i).val.elt : Set Ω) \ (v : Set Ω)
  have dec (i : ℕ) : F (i+1) ⊆ F i :=
    fun _ hx => ⟨((le i (c i)).trans inf_le_left) hx.1, hx.2⟩
  have nz (i : ℕ) : (F i).Nonempty := by
    by_contra h
    apply (c i).property
    exact inf_le_right.trans (openSub_mono (randomMap.monotone
      (fun x hx => by_contra fun hv => h ⟨x,hx,hv⟩)))
  have cl (i : ℕ) : IsClosed (F i) := (closed_elt _).inter v.isOpen.isClosed_compl
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    F dec nz (cl 0).isCompact cl
  have mem := Set.mem_iInter.mp hx
  exact ⟨x, fun i => ((le i (c i)).trans inf_le_right) (mem (i+1)).1, (mem 0).2⟩

/-- Classical sets of outer measure zero. No measurability required. -/
abbrev StreamNull := {A : Set Ω // m A = 0}

/-- An upper comparison with open sublocales, given in terms of streams. -/
def Describes (p : Piece) (A : StreamNull) : Prop :=
  ∀ v : V, A.val ⊆ v → p.val ≤ openSub (randomMap v)

private theorem cheap : Tendsto (fun n : ℕ => (2⁻¹ : ℝ≥0∞)^n) atTop (nhds 0) :=
  ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.inv_lt_one.mpr (by norm_num))

private theorem price_pos (n : ℕ) : 0 < (2⁻¹ : ℝ≥0∞)^n :=
  pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by norm_num)))

/-- Every null piece admits an ordinary null description. -/
theorem describe (p : Piece) : ∃ A : StreamNull, Describes p A := by
  have ex (n : ℕ) : ∃ v : V, p.val ≤ openSub (randomMap v) ∧
      m (v : Set Ω) < (2⁻¹ : ℝ≥0∞)^n := by
    have lt : (μ).outerSub p.val < (2⁻¹ : ℝ≥0∞)^n := by rw [p.property]; exact price_pos n
    obtain ⟨u,h⟩ := iInf_lt_iff.mp lt
    obtain ⟨sub,small⟩ := iInf_lt_iff.mp h
    induction u using SigmaSublocale.Quotient.inductionOn
    rename_i v
    exact ⟨v,sub,small⟩
  choose U sub small using ex
  let A := ⋂ i, (U i : Set Ω)
  have zero : m A = 0 := le_zero_iff.mp (ge_of_tendsto' cheap fun i =>
    (measure_mono (Set.iInter_subset _ i)).trans (small i).le)
  refine ⟨⟨A,zero⟩, fun v incl => ?_⟩
  by_contra bad
  obtain ⟨x,hx,miss⟩ := stream_witness U v sub bad
  exact miss (incl (Set.mem_iInter.mpr hx))

/-- Covering an ordinary null set by arbitrarily cheap open tests
yields one exact null region containing every piece described by it
or by any subset of it. -/
theorem envelope (A : StreamNull) :
    ∃ q : Piece, q.val.IsGDelta ∧
      ∃ U : ℕ → V, (∀ i, A.val ⊆ U i) ∧
        q.val = SigmaSublocale.iInf (fun i => openSub (randomMap (U i))) := by
  have ex (n : ℕ) : ∃ v : V, A.val ⊆ v ∧ m (v : Set Ω) < (2⁻¹ : ℝ≥0∞)^n := by
    obtain ⟨v,sub,h,small⟩ := A.val.exists_isOpen_lt_of_lt ((2⁻¹ : ℝ≥0∞)^n)
      (show m A.val < _ by rw [A.property]; exact price_pos n)
    exact ⟨⟨v,h⟩,sub,small⟩
  choose U sub small using ex
  let q := SigmaSublocale.iInf (fun i => openSub (randomMap (U i)))
  have zero : (μ).outerSub q = 0 := by
    apply le_zero_iff.mp
    exact ge_of_tendsto' cheap fun i => ((μ).outerSub_le_of_le
      (SigmaSublocale.iInf_le (fun j => openSub (randomMap (U j))) i)).trans (small i).le
  exact ⟨⟨q,zero⟩, ⟨fun i => randomMap (U i), rfl⟩, U, sub, rfl⟩

end
end CantorSpace.NullPieces
