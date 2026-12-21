/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.MidpointPath
import LocaleLean.Integration.GeneratedBands

/-! # Absolute continuity from fair mixing alone

A probability q is absolutely continuous with respect to p iff it can
be built by one countable fair mixture of probabilities accessible by
finitely splitting p. Equivalently every countably closed face
containing p also contains q. All three conditions use no topology.
-/

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice NullMixtures
noncomputable section


namespace NullMixtures
variable {D E : Type*} {m : D → D → D} {n : E → E → E} {p q : D}

/-- Membership in every countably closed face containing p. -/
def Dominated (m : D → D → D) (q p : D) :=
  ∀ W, CountableFace m W → p ∈ W → q ∈ W

/-- One countable fair mixture of finite descendants of p. -/
def Expansion (m : D → D → D) (q p : D) :=
  ∃ f r : ℕ → D, r 0 = q ∧ Chain m f r ∧ ∀ i, ∃ k, Path m (f i) k p

theorem Expansion.dominated (e : Expansion m q p) : Dominated m q p := by
  obtain ⟨f,r,rfl,c,h⟩ := e
  exact fun _ a w => a.limit f r c fun i => (h i).elim fun _ k => k.mem a w

theorem Dominated.map {F : D → E} (k : Dominated m q p)
    (h : ∀ u v, F (m u v) = n (F u) (F v)) : Dominated n (F q) (F p) :=
  fun W a => k (F ⁻¹' W) (a.pre h)

end NullMixtures

namespace ProbabilityLaw
open FiniteLaw
variable {X : Type*} [SigmaFrame X] {p q r : ProbabilityLaw X}
  {W : Set (ProbabilityLaw X)} {μ ν : FiniteLaw X}
open RowOpens (weight)

theorem price_mix (p q : ProbabilityLaw X) (A : SigmaSublocale X) :
    (mix p q).finite.price A = 2⁻¹ * (p.finite.price A + q.finite.price A) := by
  have e : (mix p q).finite = (p.finite + q.finite).scale 2⁻¹ (by simp) := by
    apply FiniteLaw.ext
    intro x
    simp only [scale_apply,FiniteLaw.add_apply,finite_apply,mix_apply,mul_comm]
  rw [e,price_scale _ _ (by simp),price_add]

theorem price_series (f : ℕ → ProbabilityLaw X) (A : SigmaSublocale X) :
    (series f 0).finite.price A = ∑' n, weight n * (f n).finite.price A := by
  have a (n) : weight n ≠ ∞ := ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top (by simp))
  have e : (series f 0).finite.IsSeries (fun n => (f n).finite.scale (weight n) (a n)) := by
    intro x
    simp only [scale_apply,finite_apply,series_apply,zero_add]
  rw [e.prices]
  exact tsum_congr fun i => price_scale _ _ (by simp [RowOpens.weight]) _

theorem null_series (f : ℕ → ProbabilityLaw X) (A : SigmaSublocale X) :
    (series f 0).finite.price A = 0 ↔ ∀ n, (f n).finite.price A = 0 := by
  rw [price_series,tsum_eq_zero_iff]
  exact forall_congr' fun n => by simp [RowOpens.weight]

theorem price_face (A : SigmaSublocale X) :
    CountableFace mix {p : ProbabilityLaw X | p.finite.price A = 0} where
  split p q := by simp [price_mix]
  limit f r c h := by rw [series_unique f c]; exact (null_series f A).mpr h

theorem ac_of_dominated (h : Dominated mix q p) : q.finite.AC p.finite :=
  fun A => h _ (price_face A)

theorem normalized_ac (h : μ ≠ 0) :
    (normalized μ h).finite.AC μ ∧ μ.AC (normalized μ h).finite := by
  rw [finite_normalized]
  refine ⟨(AC.refl _).scale _,fun A z => ?_⟩
  rw [price_scale _ _ (ENNReal.inv_ne_zero.mpr (μ.ne_top _)),mul_eq_zero] at z
  exact z.resolve_left (ENNReal.inv_ne_zero.mpr (μ.ne_top _))

theorem split_ac (h : q.finite.AC p.finite) :
    ∃ s r, q = mix s r ∧ (∃ k, Path mix s k p) ∧ r.finite.AC p.finite := by
  obtain ⟨τ,l,⟨n,b⟩,t⟩ := h.approx
    (by simpa only [finite_apply,top] using ENNReal.one_half_lt_one)
  have u : 0 < τ ⊤ := lt_trans (by simp) t
  have nz : τ ≠ 0 := fun e => u.ne' (by simp [e])
  let s := normalized τ nz
  have d (A) : s.finite.price A ≤ 2 * τ.price A := by
    have k : (τ ⊤)⁻¹ ≤ 2 := by
      rw [← inv_inv (2 : ℝ≥0∞)]
      exact ENNReal.inv_le_inv.mpr t.le
    unfold s
    rw [finite_normalized,price_scale _ _ (ENNReal.inv_ne_zero.mpr (τ.ne_top _))]
    exact mul_le_mul_left k _
  obtain ⟨r,e⟩ := (split_iff (p := q) (q := s)).mpr (le_iff_prices.mpr fun A => by
    rw [price_add,← two_mul]
    exact (d A).trans (mul_le_mul_right (le_iff_prices.mp l A) _))
  refine ⟨s,r,e,path_bounded.mpr ⟨2*n,fun A => ?_⟩,fun A z => ?_⟩
  · rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
    exact (d A).trans (mul_le_mul_right (b A) _)
  have k := h A z
  rw [e] at k
  exact (((price_face A).split s r).mp k).2

theorem expansion_of_ac (h : q.finite.AC p.finite) : Expansion mix q p := by
  let D := {u : ProbabilityLaw X // u.finite.AC p.finite}
  have step (u : D) : ∃ (s : ProbabilityLaw X) (v : D),
      u.val = mix s v.val ∧ ∃ k, Path mix s k p := by
    obtain ⟨s,r,e,k,l⟩ := split_ac u.property
    exact ⟨s,⟨r,l⟩,e,k⟩
  choose s v a b using step
  let r : ℕ → D := Nat.rec ⟨q,h⟩ (fun _ u => v u)
  exact ⟨s ∘ r,fun i => (r i).val,rfl,fun i => a (r i),fun i => b (r i)⟩

theorem ac_iff_expansion : q.finite.AC p.finite ↔ Expansion mix q p :=
  ⟨expansion_of_ac,fun k => ac_of_dominated k.dominated⟩

theorem ac_iff_dominated : q.finite.AC p.finite ↔ Dominated mix q p :=
  ⟨fun h => (expansion_of_ac h).dominated,ac_of_dominated⟩

theorem map_ac {Y : Type*} [SigmaFrame Y] {F : ProbabilityLaw X → ProbabilityLaw Y}
    (h : ∀ u v, F (mix u v) = mix (F u) (F v)) (k : q.finite.AC p.finite) :
    (F q).finite.AC (F p).finite :=
  ac_of_dominated ((ac_iff_dominated.mp k).map h)

end ProbabilityLaw
end
