/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.AtomicProbability
import LocaleLean.Integration.ExtensionCone

/-! # When does a point mass extend?

A countable basis isolates every point by countably many Boolean
conditions. A Dirac law can then extend to the region lattice if and
only if the atom is complemented. Such an extension is unique.
-/

namespace Point
open SigmaSublocale SigmaCompleteLattice
variable {X : Type*} [SigmaFrame X] (p : Point X)

/-- All reports false at a point lie under one false report whenever
σ-ideals are principal. We use the countable basis version here. -/
theorem greatest_false (basis : SigmaFrame.HasCountableBasis X) :
    ∃ u, ∀ a, ¬ p a ↔ a ≤ u := by
  obtain ⟨u,e,l⟩ := exists_greatest_rep basis (SigmaSublocale.kernel p) ⊥
  have n : ¬ p u := fun h => (show p ⊥ = False from p.map_bot).mp
    ((show p ⊥ = p u from e).mpr h)
  refine ⟨u,fun a => ⟨fun h => l _ ?_,fun h k => n (p.monotone h k)⟩⟩
  rw [bot_sup_eq,SigmaSublocale.mem_kernel,p.map_bot]
  exact propext ⟨False.elim,h⟩

theorem countable_kernel (basis : SigmaFrame.HasCountableBasis X) :
    ∃ c : ℕ → SigmaSublocale X, (∀ i, Constructible (c i)) ∧
      SigmaSublocale.kernel p = ⨅ i, c i := by
  classical
  obtain ⟨u,largest⟩ := p.greatest_false basis
  obtain ⟨b,test⟩ := basis
  let v (i) := if p (b i) then b i else ⊤
  let c (i) := closedSub u ⊓ openSub (v i)
  let Z := ⨅ i, c i
  have inU : SigmaSublocale.kernel p ≤ closedSub u := by
    apply (closedSub_isCompl_openSub u).le_left_iff.mpr
    apply disjoint_iff.mpr
    exact (p.kernel_atom.le_iff.mp inf_le_left).resolve_right fun h =>
      (largest u).mpr le_rfl ((p.kernel_le_open_iff u).mp (h.ge.trans inf_le_right))
  refine ⟨c,fun _ => (Constructible.closed _).inf (Constructible.opens _),le_antisymm
    (le_iInf fun i => le_inf inU ((p.kernel_le_open_iff _).mpr ?_)) ?_⟩
  · unfold v
    split
    · assumption
    rw [p.map_top]
    trivial
  have yes (a : X) (y : p a) : Z ⊓ openSub a = Z := by
    have ex : ∃ i, b i ≤ a ∧ p (b i) := by
      by_contra! miss
      exact (largest a).mpr (test a u fun i l => (largest _).mp (miss i l)) y
    obtain ⟨i,l,m⟩ := ex
    apply inf_eq_left.mpr
    exact (_root_.iInf_le c i).trans (inf_le_right.trans
      (openSub_mono (show v i ≤ a by simp [v,m,l])))
  have no (a : X) (n : ¬ p a) : Z ⊓ openSub a = ⊥ := by
    exact ((closedSub_isCompl_openSub a).disjoint.mono_left
      ((_root_.iInf_le c 0).trans (inf_le_left.trans (closedSub_anti ((largest _).mp n))))).eq_bot
  intro a d (e : p a = p d)
  apply (rel_iff_restrictions Z a d).mpr
  by_cases h : p a
  · rw [yes a h,yes d (e.mp h)]
  rw [no a h,no d (mt e.mpr h)]

end Point

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
open SigmaSublocale (openSub closedSub Constructible)
variable {X : Type*} [SigmaFrame X]

open SigmaSublocale (kernel)

def pointLaw (p : Point X) : FiniteLaw X := ⟨dirac p,inferInstance⟩

theorem point_carrier (p : Point X) : (pointLaw p).carrier = kernel p := by
  refine (p.kernel_atom.le_iff.mp (carrier_le.mpr fun a b (h : p a = p b) => ?_)).resolve_left ?_
  · change dirac p a = dirac p b
    rw [dirac_apply,dirac_apply,h]
  intro z
  have t : (pointLaw p) ⊤ = 1 := IsProbabilityValuation.measure_top (μ := dirac p)
  rw [eq_zero_of_carrier z,zero_apply] at t
  exact zero_ne_one t

theorem boolean_of_point_complement (p : Point X) (k : IsComplemented (kernel p)) :
    (pointLaw p).BooleanContinuity := by
  have h : (atAtom p.kernel_atom k).onOpens = (pointLaw p).val := atPoint p k
  obtain ⟨B,e⟩ := k
  have c := (carrier_test h).mpr ((agree_compl h (A := (pointLaw p).carrier)
    (B := B) (by rw [point_carrier]; exact e)).trans (pointLaw p).carrier_price)
  exact (boolean_iff_valuation _).mpr ⟨_,(cocontinuous_iff h).mp c⟩

theorem point_cocontinuous (p : Point X) (basis : SigmaFrame.HasCountableBasis X)
    {ρ : SigmaValuation (SigmaSublocale X)} (h : ρ.onOpens = dirac p) :
    ρ.IsCocontinuous := by
  have e : ρ.onOpens = (pointLaw p).val := h
  obtain ⟨c,t,m⟩ := p.countable_kernel basis
  apply (carrier_test e).mpr
  refine Eq.trans ?_ (pointLaw p).carrier_price
  rw [point_carrier,m]
  exact agree_meet e (fun i => ⟨_,(Split.choose (t i)).pair⟩)


/-- Every atom charged by a finite region law is complemented, provided
the base has a countable basis. No atomic cover is required. -/
theorem complemented_of_positive (basis : SigmaFrame.HasCountableBasis X)
    {ρ : SigmaValuation (SigmaSublocale X)} [ρ.IsFiniteValuation] {A : SigmaSublocale X}
    (atom : IsAtom A) (pos : ρ A ≠ 0) : IsComplemented A := by
  obtain ⟨c,t,e⟩ := (Point.ofAtom atom).countable_kernel basis
  rw [Point.kernel_ofAtom atom] at e
  choose d k _ using fun i => SigmaSublocale.Constructible.complement (t i)
  have full : A ⊔ σSup d = ⊤ := e.symm ▸ join_complements k
  let μ : FiniteLaw X := ⟨ρ.onOpens,⟨by rw [onOpens_top]; exact ρ.measure_ne_top _⟩⟩
  have h : ρ.onOpens = μ.val := rfl
  have z : ρ (A ⊓ σSup d) = 0 := by
    have m := ρ.modular A (σSup d)
    rw [full,e,agree_meet h (fun i => ⟨_,k i⟩),complement_cost h k] at m
    rw [e]
    apply (ENNReal.add_right_inj (ρ.measure_ne_top ⊤)).mp
    have a : μ ⊤ = ρ ⊤ := ρ.onOpens_top
    exact m.symm.trans (a.trans (add_zero _).symm)
  exact ⟨_,IsCompl.of_eq ((atom.le_iff.mp inf_le_left).resolve_right
    (fun u => pos (u ▸ z))) full⟩

theorem point_extension_iff (p : Point X) (basis : SigmaFrame.HasCountableBasis X) :
    (∃ ρ : SigmaValuation (SigmaSublocale X), ρ.onOpens = dirac p) ↔
      IsComplemented (kernel p) := by
  refine ⟨?_,fun k => ⟨_,atPoint p k⟩⟩
  rintro ⟨ρ,h⟩
  have e : ρ.onOpens = (pointLaw p).val := h
  have := finite_of_agree e
  have m := (carrier_test e).mp (point_cocontinuous p basis h)
  rw [point_carrier] at m
  exact complemented_of_positive basis p.kernel_atom (m.trans_ne
    ((IsProbabilityValuation.measure_top (μ := dirac p)).trans_ne one_ne_zero))

theorem point_extension_unique (p : Point X) (basis : SigmaFrame.HasCountableBasis X)
    {ρ τ : SigmaValuation (SigmaSublocale X)} (h : ρ.onOpens = dirac p)
    (e : τ.onOpens = dirac p) : ρ = τ := by
  have := finite_of_agree (μ := pointLaw p) h
  exact (point_cocontinuous p basis h).open_ext (point_cocontinuous p basis e) (h.trans e.symm)

end SigmaValuation.FiniteLaw
end
