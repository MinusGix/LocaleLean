/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CoframeLifting
import LocaleLean.Integration.UniformAC

/-! # Dyadic paths in the space of probabilities

The probabilities accessible by descending n levels in a fair splitting
of p are exactly those bounded above by 2^n times p in the sublaw order.
This also identifies the two-sided bounded-density relation intrinsically.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
variable {X : Type*} [SigmaFrame X]
  {μ ν ρ τ : FiniteLaw X} {A B : SigmaSublocale X}

theorem scale_le_self {r : ℝ≥0∞} (f : r ≠ ∞) (k : r ≤ 1) :
    μ.scale r f ≤ μ := by
  by_cases h : r = 0
  · rw [eq_zero_of_top (μ := μ.scale r f) (by simp [h])]
    exact bot_le
  apply le_iff_prices.mpr
  intro C
  rw [price_scale _ _ h]
  exact mul_le_of_le_one_left' k

theorem between_totals (h : μ ≤ ν) {r : ℝ≥0∞} (l : μ ⊤ ≤ r) (u : r ≤ ν ⊤) :
    ∃ ρ, μ ≤ ρ ∧ ρ ≤ ν ∧ ρ ⊤ = r := by
  obtain ⟨τ,rfl⟩ := le_iff_exists.mp h
  rw [add_apply] at u
  by_cases e : τ ⊤ = 0
  · rw [e,add_zero] at u
    exact ⟨μ,le_rfl,le_sum _ _,le_antisymm l u⟩
  let a := (r - μ ⊤) / τ ⊤
  have k : a ≤ 1 := (ENNReal.div_le_iff e (τ.ne_top _)).mpr (by
    rw [one_mul,tsub_le_iff_right,add_comm]
    exact u)
  have f := ne_top_of_le_ne_top ENNReal.one_ne_top k
  refine ⟨μ + τ.scale a f,le_sum _ _,add_mono le_rfl (scale_le_self _ k),?_⟩
  rw [add_apply,scale_apply,show a * τ ⊤ = _ from ENNReal.div_mul_cancel e (τ.ne_top _),
    add_tsub_cancel_of_le l]

end SigmaValuation.FiniteLaw
end

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice NullMixtures
noncomputable section


namespace NullMixtures
variable {D : Type*} {m : D → D → D} {p q : D} {Z : Set D}

/-- Follow the first child in n successive splittings. -/
def Path (m : D → D → D) (q : D) : ℕ → D → Prop
  | 0, p => p = q
  | n+1, p => ∃ r s, p = m r s ∧ Path m q n r

theorem Path.mem {n : ℕ} (k : Path m q n p) (h : CountableFace m Z) (a : p ∈ Z) :
    q ∈ Z := by
  induction n generalizing p with
  | zero => exact (show p = q from k) ▸ a
  | succ n ih =>
    obtain ⟨r,s,rfl,l⟩ := k
    exact ih l ((h.split _ _).mp a).1

end NullMixtures

namespace ProbabilityLaw
open FiniteLaw
variable {X : Type*} [SigmaFrame X] {p q r : ProbabilityLaw X}
  {W : Set (ProbabilityLaw X)} {μ ν : FiniteLaw X}

@[simp] theorem finite_apply (p : ProbabilityLaw X) (x : X) : p.finite x = p x := rfl

theorem finite_injective : Function.Injective (finite (X := X)) :=
  fun _ _ e => ext fun x => congrArg (fun μ : FiniteLaw X => μ x) e

theorem nonzero (p : ProbabilityLaw X) : p.finite ≠ 0 := by
  intro h
  have := congrArg (fun μ : FiniteLaw X => μ ⊤) h
  simp at this

def normalized (μ : FiniteLaw X) (h : μ ≠ 0) : ProbabilityLaw X :=
  ⟨μ.val.normalize,μ.val.normalize_probability (mt eq_zero_of_top h)⟩

theorem finite_normalized (h : μ ≠ 0) :
    (normalized μ h).finite = μ.scale (μ ⊤)⁻¹
      (ENNReal.inv_ne_top.mpr (mt eq_zero_of_top h)) := by
  apply FiniteLaw.ext
  intro x
  rfl

theorem split_iff : (∃ r, p = mix q r) ↔ q.finite ≤ p.finite + p.finite := by
  have iff (s : ProbabilityLaw X) :
      p = mix q s ↔ q.finite + s.finite = p.finite + p.finite := by
    constructor
    · rintro rfl
      apply FiniteLaw.ext
      intro x
      simp only [FiniteLaw.add_apply,finite_apply,mix_apply,← mul_two,mul_assoc,
        ENNReal.inv_mul_cancel (by simp : (2 : ℝ≥0∞) ≠ 0) (by simp),mul_one]
    intro e
    apply ext
    intro x
    rw [mix_apply,← finite_apply q,← finite_apply s,← FiniteLaw.add_apply,e]
    exact (double p x).symm
  constructor
  · rintro ⟨s,k⟩
    exact le_iff_exists.mpr ⟨s.finite,(iff s).mp k⟩
  intro l
  obtain ⟨τ,e⟩ := le_iff_exists.mp l
  have t : τ ⊤ = 1 := by
    have a := congrArg (fun μ : FiniteLaw X => μ ⊤) e
    simp only [FiniteLaw.add_apply,finite_apply,top] at a
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp a
  exact ⟨⟨τ.val,⟨t⟩⟩,(iff _).mpr e⟩

theorem path_iff (n : ℕ) : Path mix q n p ↔
    ∀ A, q.finite.price A ≤ 2^n * p.finite.price A := by
  induction n generalizing p with
  | zero =>
    simp only [pow_zero,one_mul,← le_iff_prices]
    change p = q ↔ _
    exact ⟨fun e => e ▸ le_rfl,fun h =>
      (finite_injective (eq_of_total h (by simp))).symm⟩
  | succ n ih =>
    constructor
    · rintro ⟨r,s,e,k⟩ A
      have t := le_iff_prices.mp (split_iff.mp ⟨s,e⟩) A
      rw [price_add,← two_mul] at t
      rw [pow_succ,mul_assoc]
      exact ((ih (p := r)).mp k A).trans (mul_le_mul_right t _)
    intro k
    have z : (2 : ℝ≥0∞)^n ≠ 0 := by simp
    have f : (2 : ℝ≥0∞)^n ≠ ∞ := ENNReal.pow_ne_top (by simp)
    let ξ := q.finite.scale (2^n)⁻¹ (ENNReal.inv_ne_top.mpr z)
    have cost (A) : ξ.price A = (2^n)⁻¹ * q.finite.price A :=
      price_scale _ _ (ENNReal.inv_ne_zero.mpr f) _
    have l : ξ ≤ p.finite + p.finite := by
      apply le_iff_prices.mpr
      intro A
      rw [cost,price_add,← two_mul,ENNReal.inv_mul_le_iff z f,← mul_assoc,← pow_succ]
      exact k A
    have lo : ξ ⊤ ≤ 1 := by
      simp only [ξ,scale_apply,finite_apply,top,mul_one]
      apply (ENNReal.inv_le_iff_le_mul (by simp) (by simp)).mpr
      rw [mul_one]
      exact one_le_pow₀ (by norm_num)
    obtain ⟨ρ,t,u,v⟩ := between_totals l lo (by simp)
    let r : ProbabilityLaw X := ⟨ρ.val,⟨v⟩⟩
    obtain ⟨s,e⟩ := (split_iff (p := p) (q := r)).mpr u
    refine ⟨r,s,e,ih.mpr fun A => ?_⟩
    exact (ENNReal.inv_mul_le_iff z f).mp ((cost A).ge.trans (le_iff_prices.mp t A))

theorem path_bounded :
    (∃ n, Path mix q n p) ↔ p.finite.BoundedBy q.finite := by
  constructor
  · rintro ⟨n,k⟩
    exact ⟨2^n,fun A => by simpa using (path_iff n).mp k A⟩
  rintro ⟨n,k⟩
  refine ⟨n,(path_iff n).mpr fun A => (k A).trans (mul_le_mul_left ?_ _)⟩
  exact_mod_cast (Nat.lt_two_pow_self (n := n)).le

end ProbabilityLaw
end
