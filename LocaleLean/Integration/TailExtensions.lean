/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.TailPrices

/-! # Uniqueness and the two finite cover conditions on the tail chain

All region σ-valuations are cocontinuous on filtered sets with one
finite-price member. This does not ensure uniqueness under a σ-finite
cover by regions, even when all prices of ordinary points are fixed.
-/

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice
namespace TailOpens
noncomputable section
open SigmaSublocale (kernel openSub closedSub)

variable (μ : SigmaValuation Opens)

theorem open_finite_iff : μ.IsSigmaFiniteValuation ↔ μ ⊤ ≠ ∞ := by
  refine ⟨fun h => ?_,fun f => ⟨fun _ => ⊤,monotone_const,σSup_const _,fun _ => f⟩⟩
  obtain ⟨u,_,e,k⟩ := h.exists_cover
  have yes : evalAt 0 (σSup u) := by rw [e]; trivial
  rw [(evalAt 0).map_σSup,Point.σSup_prop_iff] at yes
  obtain ⟨n,l⟩ := yes
  have top : u n = ⊤ := top_unique (tail_zero.ge.trans (tail_le.mpr l))
  rw [← top]; exact k _

theorem equal_of_weights {ρ τ : SigmaValuation Region} (a : ρ star = τ star)
    (b : ∀ i, ρ (dot i) = τ (dot i)) : ρ = τ := by
  apply atoms.laws.injective
  apply Subtype.ext
  funext i
  induction i using OnePoint.rec with
  | infty => exact a
  | coe i => exact b i

theorem finite_second {ρ τ : SigmaValuation Region} (e : ρ.onOpens = μ)
    (f : τ.onOpens = μ) (h : μ (tail 1) ≠ ∞) : ρ = τ := by
  have a : ρ.onOpens (tail 1) ≠ ∞ := by rwa [e]
  have b : τ.onOpens (tail 1) ≠ ∞ := by rwa [f]
  refine equal_of_weights ((star_zero ρ a).trans (star_zero τ b).symm) fun i => ?_
  have k : μ (tail (i+1)) ≠ ∞ :=
    ne_top_of_le_ne_top h (μ.mono (tail_anti (Nat.succ_le_succ (Nat.zero_le i))))
  have j := split ρ i
  have l := split τ i
  rw [e] at j
  rw [f] at l
  exact (ENNReal.add_left_inj k).mp (j.symm.trans l)

def initialWeight (t : ℝ≥0∞) (i : ℕ) : ℝ≥0∞ :=
  if i = 0 then t else μ (tail i) - μ (tail (i+1))

theorem change_first (e : residual μ = 0) (h : μ (tail 1) = ∞) (t) :
    (stableLaw (initialWeight μ t)).onOpens = μ := by
  apply (extend_zero_iff _ μ e).mpr
  intro i
  rw [stableLaw_dot,initialWeight]
  split
  next k =>
    subst i
    rw [zero_add,h,add_top]
    exact top_unique (h.ge.trans (μ.mono (tail_anti (Nat.zero_le _))))
  exact (tsub_add_cancel_of_le (μ.mono (tail_anti (Nat.le_succ _)))).symm

theorem unique_iff : (∃! ρ : SigmaValuation Region, ρ.onOpens = μ) ↔
    residual μ = 0 ∧ μ (tail 1) ≠ ∞ := by
  constructor
  · intro h
    have e : residual μ = 0 := by
      refine ((extension_iff μ).mp h.exists).resolve_right fun b => ?_
      have k := h.unique (existence_infinite μ b 0) (existence_infinite μ b 1)
      exact zero_ne_one ((counting_star 0).symm.trans
        ((congrArg (fun ρ : SigmaValuation Region => ρ star) k).trans (counting_star 1)))
    refine ⟨e,fun b => ?_⟩
    have k := h.unique (change_first μ e b 0) (change_first μ e b 1)
    have l := congrArg (fun ρ : SigmaValuation Region => ρ (dot 0)) k
    simp [stableLaw_dot,initialWeight] at l
  rintro ⟨e,h⟩
  exact ⟨_,existence_zero μ e,fun _ f => finite_second μ f (existence_zero μ e) h⟩

theorem sigmaFinite_extension_iff :
    (∃ ρ : SigmaValuation Region, ρ.onOpens = μ ∧ ρ.IsSigmaFiniteValuation) ↔
      (μ ⊤ ≠ ∞ ∧ residual μ = 0) ∨ residual μ = ∞ := by
  constructor
  · rintro ⟨ρ,rfl,f⟩
    by_cases h : ∀ n, ρ.onOpens (tail n) = ∞
    · exact Or.inr ((residual_infinite _).mpr h)
    obtain ⟨n,k⟩ := not_forall.mp h
    refine Or.inl ⟨?_,residual_zero _ k⟩
    clear h
    induction n with
    | zero => rwa [tail_zero] at k
    | succ n ih =>
      apply ih
      rw [split]
      exact ENNReal.add_ne_top.mpr ⟨(sigmaFinite_iff ρ).mp f n,k⟩
  rintro (⟨h,z⟩|e)
  · refine ⟨_,existence_zero μ z,?_⟩
    constructor
    exact ⟨fun _ => ⊤,monotone_const,σSup_const _,fun _ => by
      rw [← onOpens_top,existence_zero μ z]; exact h⟩
  refine ⟨_,existence_infinite μ e 0,(sigmaFinite_iff _).mpr fun i => ?_⟩
  rw [counting_dot]; exact ENNReal.one_ne_top

theorem counting_zero_iff (t : ℝ≥0∞) (A : Region) :
    counting t A = 0 ↔ A = ⊥ ∨ (t = 0 ∧ A ≤ star) := by
  constructor
  · intro e
    have m (i) : ¬ dot i ≤ A := fun l =>
      one_ne_zero ((counting_dot t i).symm.trans (bot_unique
        (((counting t).mono l).trans e.le)))
    have b : A ≤ star := le_iff.mpr ⟨fun i k => (m i k).elim,fun _ => le_rfl⟩
    rcases star_atom.le_iff.mp b with z|k
    · exact Or.inl z
    rw [k,counting_star] at e
    exact Or.inr ⟨e,b⟩
  rintro (rfl|⟨rfl,l⟩)
  · exact SigmaValuation.map_bot _
  exact bot_unique (((counting 0).mono l).trans (counting_star 0).le)

/-- All choices of the price at the limit agree on every observable.
The cover by finite regions is not a finite-price open cover. -/
theorem counting_properties (t : ℝ≥0∞) :
    (counting t).onOpens = (counting 0).onOpens ∧
    ¬ (counting t).onOpens.IsSigmaFiniteValuation ∧
    (counting t).IsSigmaFiniteValuation ∧ (counting t).IsCocontinuousOnFinite ∧
    ((counting t).StablySigmaContinuous ↔ t = 0) ∧
    ((∃ ν : SigmaValuation Region, ν.IsFiniteValuation ∧
      ∀ A, ν A = 0 ↔ counting t A = 0) ↔ t = 0) := by
  have st := (stable_iff (counting t)).trans (by rw [counting_star])
  refine ⟨ext fun i => (counting_tail t i).trans (counting_tail 0 i).symm,
    fun f => ?_,(sigmaFinite_iff _).mpr ?_,cocontinuous _,st,(atoms.finite_zeros_iff _).trans st⟩
  · exact (open_finite_iff _).mp f (tail_zero ▸ counting_tail t 0)
  exact fun i => (counting_dot t i).trans_ne ENNReal.one_ne_top

end
end TailOpens
