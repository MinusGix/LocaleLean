/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PointMixtures
import LocaleLean.Integration.TailPrices

/-! # Full carriers for mutually singular laws

On the lower rays of the interval two faithful probabilities are
mutually singular. On the tails of the naturals a faithful probability
has exact singular support without any extension to regions.
-/

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice
noncomputable section

open SigmaValuation.FiniteLaw
open SigmaSublocale (openSub closedSub kernel)

namespace LowerRays

def reference : FiniteLaw Opens := ⟨length,inferInstance⟩

/-- Length gives zero Boolean price to every point. -/
theorem point_null (p : Point Opens) : reference.price (kernel p) = 0 := by
  obtain ⟨x,k⟩ := p.greatest_false basis
  have a : kernel p ≤ closedSub x := by
    apply (closedSub_isCompl_openSub _).le_left_iff.mpr
    apply disjoint_iff.mpr
    exact (p.kernel_atom.le_iff.mp inf_le_left).resolve_right fun e =>
      (k x).mpr le_rfl ((p.kernel_le_open_iff x).mp (e.ge.trans inf_le_right))
  have b (y : Opens) (l : x < y) : reference.price (kernel p) + length x ≤ length y := by
    have t : kernel p ≤ openSub y :=
      (p.kernel_le_open_iff y).mpr (not_not.mp fun q => l.not_ge ((k y).mp q))
    exact (add_le_add_left (reference.price_mono (le_inf t a)) _).trans_eq
      (reference.price_difference l.le)
  have top : x < ⊤ := lt_top_iff_ne_top.mpr fun e => by
    have h := (k ⊤).mpr e.ge
    rw [p.map_top] at h
    exact h trivial
  let z : Opens := ⟨reference.price (kernel p) + length x,b _ top⟩
  by_contra n
  have l : x < z := by
    change length x < reference.price (kernel p) + length x
    rw [add_comm]
    exact ENNReal.lt_add_right (length.measure_ne_top x) n
  obtain ⟨y,u,v⟩ := exists_between l
  exact v.not_ge (b y u)

theorem singular_faithful : ∃ ν : FiniteLaw Opens, ν.val.IsProbabilityValuation ∧
    Random.IsFaithful ν.val ∧ ν.Singular reference ∧
      (∀ A, reference.price A = 0 → ν.price A ≠ 1) ∧
      (∀ A, ν.price A = 0 → reference.price A ≠ 1) := by
  obtain ⟨c,m,e⟩ := SigmaSublocale.countable_atoms_of_dense_chain le_total basis
  let p := fun n => Point.ofAtom (m n)
  let ν := pointMix p
  have t : ν.carrier = ⊤ := by
    rw [pointMix_carrier]
    exact (iSup_congr fun n => Point.kernel_ofAtom (m n)).trans e
  have a : ν ⊤ = 1 := IsProbabilityValuation.measure_top
  have b : reference ⊤ = 1 := rfl
  refine ⟨ν,inferInstance,(carrier_top _).mp t,(pointMix_singular p).mpr
    (fun i => point_null _),?_,?_⟩
  · intro A h l
    have u := top_unique (t.ge.trans (full_iff.mp (l.trans a.symm)))
    rw [u,price_top,b] at h
    exact one_ne_zero h
  intro A h l
  have u := top_unique (((carrier_top reference).mpr strict).ge.trans
    (full_iff.mp (l.trans b.symm)))
  rw [u,price_top,a] at h
  exact one_ne_zero h

theorem not_exact : ¬ reference.ExactSingularity := by
  obtain ⟨ν,_,k,s,_⟩ := singular_faithful
  intro h
  have t := h ν s
  rw [(carrier_top _).mpr k,price_top] at t
  exact one_ne_zero t

end LowerRays

namespace TailOpens

def every : ℕ → Point Opens
  | 0 => limit
  | n+1 => evalAt n

def allPoints := pointMix every

theorem allPoints_zero {A : Region} : allPoints.price A = 0 ↔ A = ⊥ := by
  refine ⟨fun z => bot_unique (le_iff.mpr ?_),fun e => by rw [e,price_bot]⟩
  have t := (pointMix_null every).mp z
  exact ⟨fun i l => (t (i+1) l).elim,fun l => (t 0 l).elim⟩

theorem allPoints_strict : Random.IsFaithful allPoints.val := by
  rw [← carrier_top,allPoints,pointMix_carrier]
  exact covers fun i => le_iSup (fun n => kernel (every n)) (i+1)

theorem allPoints_exact : allPoints.ExactSingularity := by
  apply exactSingularity_iff.mpr
  intro f h
  simp only [allPoints_zero] at h ⊢
  simp [h]

theorem allPoints_no_extension :
    ¬ ∃ ρ : SigmaValuation Region, ρ.onOpens = allPoints.val := by
  intro k
  have h := (faithful_iff_extension (μ := allPoints) allPoints_strict).mpr k
  have z := star_zero h.extension (n := 0) (by rw [h.on_opens]; exact allPoints.ne_top _)
  exact star_atom.ne_bot (allPoints_zero.mp z)

end TailOpens
end
