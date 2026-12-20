/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CalibrationCardinal
import LocaleLean.Integration.SingularExamples

/-! # The cost of calibrating a countably based logic with many points

The cardinality of the point space bounds the number of references
from below up to a countable factor. For the lower rays of the real
unit interval the minimum is the continuum, despite the existence
of a faithful probability and a countable basis.
-/

open Cardinal
open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
variable {X : Type*} [SigmaFrame X]
  {μ ν ρ τ : FiniteLaw X} {A B : SigmaSublocale X}
open SigmaSublocale (kernel)

theorem point_injective : Function.Injective (pointLaw (X := X)) := by
  intro p q e
  have t : kernel p = kernel q := by rw [← point_carrier,← point_carrier,e]
  exact SigmaFrameHom.ext fun x => propext (by
    rw [← p.kernel_le_open_iff,← q.kernel_le_open_iff,t])

theorem point_singular {p q : Point X} (d : p ≠ q) : (pointLaw p).Singular (pointLaw q) := by
  apply Singular.of_carrier
  rw [point_carrier,point_zero]
  intro l
  have t := (p.kernel_atom.le_iff.mp l).resolve_left q.kernel_ne_bot
  exact d (SigmaFrameHom.ext fun x => propext (by
    rw [← p.kernel_le_open_iff,← q.kernel_le_open_iff,t]))

theorem Total.points {H : Set (FiniteLaw X)} (h : Total H) : #(Point X) ≤ #H * ℵ₀ := by
  rw [← mk_range_eq _ (point_injective (X := X))]
  apply h.cardinal_bound
  · rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩ k
    exact point_singular (mt (congrArg pointLaw) k)
  rintro _ ⟨p,rfl⟩ e
  have b := point_price_one p
  rw [e,price_zero] at b
  exact zero_ne_one b

theorem basis_injection (basis : SigmaFrame.HasCountableBasis X) :
    Nonempty (FiniteLaw X ↪ (Finset ℕ → ℝ)) := by
  classical
  obtain ⟨b,g⟩ := basis
  refine ⟨fun μ s => (μ (s.sup b)).toReal,fun μ ν e => ext fun x => ?_⟩
  let T (n : ℕ) := (Finset.range n).filter fun i => b i ≤ x
  let u (n : ℕ) := (T n).sup b
  have m : Monotone u := fun _ _ l =>
    Finset.sup_mono (Finset.filter_subset_filter _ (Finset.range_mono l))
  have k : x = σSup u := by
    apply le_antisymm (g _ _ fun i l => ?_) (σSup_le _ _ fun n =>
      Finset.sup_le fun _ a => (Finset.mem_filter.mp a).2)
    exact (Finset.le_sup (s := T (i+1)) (f := b)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _),l⟩)).trans (le_σSup u _)
  rw [k,μ.val.σcontinuous m,ν.val.σcontinuous m]
  exact iSup_congr fun i => (ENNReal.toReal_eq_toReal_iff' (μ.ne_top _) (ν.ne_top _)).mp
    (congrFun e (T i))

theorem cardinal_of_basis {Y : Type} [SigmaFrame Y] (basis : SigmaFrame.HasCountableBasis Y) :
    #(FiniteLaw Y) ≤ 𝔠 := by
  obtain ⟨e⟩ := basis_injection basis
  refine (mk_le_of_injective e.injective).trans_eq ?_
  rw [mk_arrow,lift_id,lift_id,mk_real,mk_eq_aleph0,continuum_power_aleph0]

theorem Rigid.cardinal {Y : Type} [SigmaFrame Y] {H : Set (FiniteLaw Y)}
    (h : Rigid H) (basis : SigmaFrame.HasCountableBasis Y) (p : 𝔠 ≤ #(Point Y)) : #H = 𝔠 := by
  refine le_antisymm ((mk_set_le _).trans (cardinal_of_basis basis)) ?_
  exact le_of_not_gt fun c => (mul_lt_of_lt aleph0_le_continuum c aleph0_lt_continuum).not_ge
    (p.trans (rigid_iff.mp h).points)

end SigmaValuation.FiniteLaw

namespace LowerRays
open SigmaValuation SigmaValuation.FiniteLaw

theorem many_points : 𝔠 ≤ #(Point Opens) := by
  let u (p : Set.Ico (0 : ℝ) 1) : Opens :=
    ⟨ENNReal.ofReal p.val,(ENNReal.ofReal_lt_one.mpr p.property.2).le⟩
  have a (p) : u p ≠ ⊤ :=
    ne_of_lt (show ENNReal.ofReal p.val < 1 from ENNReal.ofReal_lt_one.mpr p.property.2)
  let f := fun p => SigmaSublocale.cutPoint le_total (u p) (a p)
  rw [← mk_Ico_real (show (0 : ℝ) < 1 from zero_lt_one)]
  apply mk_le_of_injective (f := f)
  intro p q e
  have l (p q) (h : f p = f q) : u p ≤ u q :=
    not_not.mp fun n => by
      have t : f p (u p) := h.symm ▸ (show f q (u p) from n)
      exact t le_rfl
  exact Subtype.ext ((ENNReal.ofReal_eq_ofReal_iff p.property.1 q.property.1).mp
    (congrArg length (le_antisymm (l p q e) (l q p e.symm))))

theorem calibration_cost {H : Set (FiniteLaw Opens)} (h : Rigid H) : #H = 𝔠 :=
  h.cardinal basis many_points

end LowerRays
end
