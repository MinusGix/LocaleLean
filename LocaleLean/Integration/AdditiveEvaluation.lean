/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.AdditiveBounds
import LocaleLean.Integration.FinitePatches

/-! # Recognizing evaluations among additive functions of laws

To identify an additive function it suffices to check the right zero
pattern on idempotents and the value one on probabilities certain of
the test. No continuity, monotonicity or finiteness is assumed.
-/

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice NullMixtures
noncomputable section

namespace NullMixtures
variable {D : Type*}

/-- No nonzero summand of p vanishes on the test. -/
def certain (add : D → D → D) (Z : Set D) (p : D) :=
  ∀ q ∈ Z, ∀ r, add q r = p → ∀ s, add q s = s

structure Calibrated (add : D → D → D) (P Z : Set D) (f : D → ℝ≥0∞) : Prop where
  additive : ∀ p q, f (add p q) = f p + f q
  binary : ∀ p, add p p = p → (f p = 0 ↔ p ∈ Z)
  unit : ∀ p ∈ P, certain add Z p → f p = 1

end NullMixtures

namespace SigmaValuation
variable {X : Type*} [SigmaFrame X] {x : X} {p : SigmaValuation X}

theorem certain_iff (k : p ∈ units X) : certain plus (atZero x) p ↔ p x = 1 := by
  have : p.IsProbabilityValuation := k
  have t : p ⊤ = 1 := IsProbabilityValuation.measure_top
  constructor
  · intro c
    have h := c (p.restrictClosed x) (by
      change p.restrictClosed x x = 0
      rw [restrictClosed_apply,inf_idem,tsub_self]) (p.restrict x)
      (SigmaValuation.ext (p.restrictClosed_add x)) (p.restrict x)
    have e := DFunLike.congr_fun h ⊤
    rw [plus_apply,restrict_apply,p.restrictClosed_add,inf_top_eq] at e
    exact e.symm.trans t
  intro v q b r e s
  have z : q x = 0 := b
  have l : 1 ≤ r ⊤ := by
    have a := DFunLike.congr_fun e x
    rw [plus_apply,z,zero_add,v] at a
    exact a.ge.trans (r.mono le_top)
  have u := DFunLike.congr_fun e ⊤
  rw [plus_apply,t] at u
  have q0 : q ⊤ = 0 := (ENNReal.add_left_inj ENNReal.one_ne_top).mp
    (le_antisymm ((add_le_add le_rfl l).trans_eq (u.trans (zero_add _).symm))
      (by rw [zero_add]; exact le_add_self))
  exact SigmaValuation.ext fun y => by
    rw [plus_apply,show q y = 0 from bot_unique ((q.mono le_top).trans_eq q0),zero_add]

theorem eval_calibrated (x : X) :
    Calibrated plus (units X) (atZero x) (fun p => p x) :=
  ⟨fun _ _ => rfl,fun _ _ => Iff.rfl,fun _ k => (certain_iff k).mp⟩

end SigmaValuation

namespace NullMixtures.Calibrated
open SigmaSublocale (openSub)
variable {X : Type*} [SigmaFrame X] {x : X} {p : SigmaValuation X}
  {f : SigmaValuation X → ℝ≥0∞} (h : Calibrated plus (units X) (atZero x) f)
include h

/-- Vanishing on the binary principal probe propagates to every law
that vanishes on the test. -/
theorem zero (k : p x = 0) : f p = 0 := by
  let I := SigmaIdeal.principal x
  let b := I.probe.onOpens
  have j : b.ZeroInfinity := fun _ => I.probe_binary _
  have e : f b = 0 := (h.binary b (idempotent_iff.mpr j)).mpr
    (I.probe_zero.mpr (SigmaIdeal.self_mem_principal x))
  have a : b.plus p = b := absorbs_iff.mpr fun y m => p.zeroIdeal.down_closed'
    (SigmaIdeal.mem_principal.mp (I.probe_zero.mp ((j y).resolve_right m))) k
  have v := h.additive b p
  rw [a,e,zero_add] at v
  exact v.symm

private theorem scale_mono (p : SigmaValuation X) : Monotone fun a => f (p.times a) := by
  intro a b k
  have t : (p.times a).plus (p.times (b-a)) = p.times b :=
    SigmaValuation.ext fun y => by
      rw [plus_apply,times_apply,times_apply,times_apply,← add_mul,add_tsub_cancel_of_le k]
  change f (p.times a) ≤ f (p.times b)
  rw [← t,h.additive]
  exact le_self_add

private theorem scale_nat (p : SigmaValuation X) (a : ℝ≥0∞) (n : ℕ) :
    f (p.times (n * a)) = n * f (p.times a) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul,zero_mul]
    exact h.zero (by rw [times_apply,zero_mul])
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_mul,one_mul,← ih,← h.additive]
    exact congrArg f (SigmaValuation.ext fun y => by
      rw [plus_apply,times_apply,times_apply,times_apply,add_mul])

theorem scale_unit (one : f p = 1) (a : ℝ≥0∞) : f (p.times a) = a := by
  have unit (m : ℕ) : f (p.times m) = m := by
    have e : p.times 1 = p := SigmaValuation.ext fun _ => one_mul _
    simpa only [mul_one,e,one] using h.scale_nat p 1 m
  apply le_antisymm
  · by_contra! k
    obtain ⟨m,n,nz,l,r⟩ := rational_between k
    have u := (ENNReal.lt_div_iff_mul_lt (Or.inl (Nat.cast_ne_zero.mpr nz))
      (Or.inl (ENNReal.natCast_ne_top n))).mp l
    have v := (ENNReal.div_lt_iff (Or.inl (Nat.cast_ne_zero.mpr nz))
      (Or.inl (ENNReal.natCast_ne_top n))).mp r
    rw [mul_comm] at u v
    exact v.not_ge ((h.scale_nat p a n).ge.trans ((h.scale_mono p u.le).trans_eq (unit m)))
  by_contra! k
  obtain ⟨m,n,nz,l,r⟩ := rational_between k
  have u := (ENNReal.lt_div_iff_mul_lt (Or.inl (Nat.cast_ne_zero.mpr nz))
    (Or.inl (ENNReal.natCast_ne_top n))).mp l
  have v := (ENNReal.div_lt_iff (Or.inl (Nat.cast_ne_zero.mpr nz))
    (Or.inl (ENNReal.natCast_ne_top n))).mp r
  rw [mul_comm] at u v
  exact u.not_ge ((unit m).ge.trans ((h.scale_mono p v.le).trans_eq (h.scale_nat p a n)))

theorem finite (k : p x ≠ ∞) : f p = p x := by
  by_cases b : p x = 0
  · exact (h.zero b).trans b.symm
  let t := p.restrict x
  have := p.restrict_isFiniteValuation x k
  have top : t ⊤ = p x := by simp [t]
  have prob : t.normalize ∈ units X := t.normalize_probability (top.trans_ne b)
  have one : f t.normalize = 1 := h.unit _ prob ((certain_iff prob).mpr (by
    change (t ⊤)⁻¹ * p (x ⊓ x) = 1
    rw [top,inf_idem,ENNReal.inv_mul_cancel b k]))
  have e : t.normalize.times (p x) = t := SigmaValuation.ext fun y => by
    change p x * ((t ⊤)⁻¹ * t y) = _
    rw [top,← mul_assoc,ENNReal.mul_inv_cancel b k,one_mul]
  let z := p.increment x k (sup_inf_left x)
  have a : z.plus t = p := SigmaValuation.ext (p.increment_add x k (sup_inf_left x))
  have z0 : z x = 0 := by change p (x ⊔ x) - p x = 0; simp
  exact (congrArg f a).symm.trans ((h.additive z t).trans (by
    rw [h.zero z0,zero_add,← e,h.scale_unit one]))

/-- If f gives a finite value, the test is covered by countably many
opens of finite price. A single idempotent detects failure of this. -/
theorem covered_of_finite (k : f p ≠ ∞) : openSub x ∈ p.covered := by
  let b := ofZeros p.covered_lower p.covered_closed
  have a : p.plus b.onOpens = p := absorbs_iff.mpr fun _ e =>
    ofZeros_in p.covered_lower p.covered_closed (covered_finite e)
  have z : f b.onOpens = 0 :=
    (ENNReal.add_right_inj k).mp ((h.additive _ _).symm.trans
      ((congrArg f a).trans (add_zero _).symm))
  exact (ofZeros_iff p.covered_lower p.covered_closed).mp ((h.binary _
    (idempotent_iff.mpr fun _ => ofZeros_binary p.covered_lower p.covered_closed _)).mp z)

theorem identify (p : SigmaValuation X) : f p = p x := by
  by_cases k : p x ≠ ∞
  · exact h.finite k
  by_cases v : f p = ∞
  · exact v.trans (not_ne_iff.mp k).symm
  refine le_antisymm (le_top.trans_eq (not_ne_iff.mp k).symm) ?_
  rw [covered_observable (h.covered_of_finite v)]
  apply iSup_le
  intro u
  let t := p.restrict u.val
  have := p.restrict_isFiniteValuation u.val u.property
  let z := p.increment u.val u.property (sup_inf_left u.val)
  have a : z.plus t = p := SigmaValuation.ext
    (p.increment_add u.val u.property (sup_inf_left u.val))
  exact (h.finite (t.measure_ne_top x)).ge.trans
    (le_add_self.trans_eq ((h.additive z t).symm.trans (congrArg f a)))

end NullMixtures.Calibrated
end
