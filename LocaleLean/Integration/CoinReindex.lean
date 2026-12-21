/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.MotionPrice

/-! # Reindexing the observations of a coin

A permutation of coordinates gives a price-preserving automorphism of
the observable logic, of all regions, and of both orders of exceptions.
-/

open MeasureTheory TopologicalSpace
open Order SigmaValuation SigmaSublocale SigmaCompleteLattice LocaleLean.Integration
noncomputable section
namespace CantorSpace.NullPieces
open NoAlarm Toggle
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale X
local notation "μ" => randomValuation
namespace Coordinates
local notation "Ω" => (ℕ → Bool)

variable (e d : Equiv.Perm ℕ)

def read : ContinuousMap Ω Ω :=
  ⟨fun x => x ∘ e,continuous_pi fun i => continuous_apply (e i)⟩

theorem read_mass : cantorMeasure.map (read e) = cantorMeasure := by
  have k : ⇑(read e) = ⇑(MeasurableEquiv.piCongrLeft (fun _ => Bool) e.symm) := by
    funext x i
    change x (e i) = Equiv.piCongrLeft (fun _ => Bool) e.symm x i
    obtain ⟨j,rfl⟩ := e.symm.surjective i
    simp
  rw [k]
  exact Measure.infinitePi_map_piCongrLeft (fun _ : ℕ => fairCoin) e.symm

def readOpens : Opens Ω →σ Opens Ω :=
  SigmaFrameHom.ofFrameHom (Opens.comap (read e))

theorem read_price (U : Opens Ω) : cantorValuation (readOpens e U) = cantorValuation U := by
  change cantorMeasure ((read e) ⁻¹' (U : Set Ω)) = cantorMeasure _
  rw [← Measure.map_apply (read e).continuous.measurable U.isOpen.measurableSet,read_mass]

def perm : X →σ X :=
  Random.mapReports opens_isFitted opens_isFitted (readOpens e) (read_price e)

theorem perm_price (x : X) : (μ) (perm e x) = (μ) x :=
  Random.mapReports_mass opens_isFitted opens_isFitted _ _ x

theorem perm_bit (i : ℕ) : perm e (bit i) = bit (e i) := by
  change randomMap (readOpens e (cylinder {i} _).elt) = randomMap _
  apply congrArg randomMap
  ext x
  change read e x ∈ (cylinder {i} (fun _ => true)).elt ↔ _
  simp [read]

theorem perm_comp (U : X) : perm d (perm e U) = perm (e.trans d) U := by
  induction U using SigmaSublocale.Quotient.inductionOn
  rfl

theorem perm_refl (U : X) : perm (Equiv.refl ℕ) U = U := by
  induction U using SigmaSublocale.Quotient.inductionOn
  rfl

theorem perm_flip (m : Set ℕ) (U : X) :
    perm e (flip m U) = flip (e '' m) (perm e U) := by
  induction U using SigmaSublocale.Quotient.inductionOn
  rename_i V
  change randomMap _ = randomMap _
  apply congrArg randomMap
  ext x
  change bits m (read e x) ∈ V ↔ read e (bits (e '' m) x) ∈ V
  have a : bits m (read e x) = read e (bits (e '' m) x) := by
    funext i
    change bits m (read e x) i = bits (e '' m) x (e i)
    rw [bits_apply,bits_apply]
    have k : e i ∈ e '' m ↔ i ∈ m :=
      ⟨by rintro ⟨j,h,p⟩; exact (e.injective p) ▸ h,Set.mem_image_of_mem e⟩
    by_cases z : i ∈ m
    · rw [ite_eq_left z,ite_eq_left (k.mpr z)]
      rfl
    rw [ite_eq_right z,ite_eq_right (mt k.mp z)]
    rfl
  rw [a]

private theorem inverse :
    (pullback (perm e.symm)) ∘ pullback (perm e) = id := by
  apply Observable.coframe_ext ((coframe_pullback _).comp (coframe_pullback _))
    (IsCoframeMap.of_iso (OrderIso.refl _))
  intro x
  simp only [Function.comp_apply,pullback_openSub,perm_comp,Equiv.self_trans_symm,perm_refl]
  rfl

def regions : L ≃o L where
  toFun := pullback (perm e)
  invFun := pullback (perm e.symm)
  left_inv := fun x => congrFun (inverse e) x
  right_inv := fun x => congrFun (inverse e.symm) x
  map_rel_iff' := by
    intro A B
    refine ⟨fun h => ?_,fun h => pullback_mono _ h⟩
    exact (congrFun (inverse e) A).ge.trans
      ((pullback_mono _ h).trans (congrFun (inverse e) B).le)

theorem regions_open (x : X) : regions e (openSub x) = openSub (perm e x) :=
  pullback_openSub _ _

theorem regions_fair : FairMotion (regions e) := ⟨_,perm_price e,rfl⟩

end Coordinates
end CantorSpace.NullPieces
end
