/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RegionTopology
import LocaleLean.Integration.AllLogics

/-! # Applying the patch selection theorem to the coframe of regions -/

open scoped ENNReal Topology
open Filter
open LocaleLean.Integration Order SigmaValuation SigmaCompleteLattice
noncomputable section
namespace SigmaSublocale
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
local notation "L" => SigmaSublocale X
local notation "B" => Clopen (SigmaSublocale X)

section
variable (ρ : SigmaValuation (SigmaSublocale X)) [IsFiniteValuation ρ]

def charge (d : B) : ℝ := (ρ d.elt).toReal

theorem charge_limits {S M : Set B}
    (k : ∀ f : ℕ → B, (∀ n, f n ∈ S) → ∃ z ∈ M, z.elt = ⨆ n, (f n).elt) :
    BooleanTopology.Limits (charge ρ) S M := by
  intro f m a
  obtain ⟨z,o,t⟩ := k f a
  let g := fun n => (f n).elt
  have e : z.elt = σSup g := t
  have l : Monotone g := fun _ _ h => m h
  have lim : Tendsto (fun i => charge ρ (f i)) atTop (𝓝 (charge ρ z)) := by
    unfold charge
    rw [e]
    apply (ENNReal.tendsto_toReal (ρ.measure_ne_top _)).comp
    rw [ρ.σcontinuous l]
    exact tendsto_atTop_iSup (ρ.mono.comp l)
  refine ⟨z,o,fun n => show (f n).elt ≤ z.elt from (le_σSup g n).trans_eq e.symm,
    fun _ h => le_of_tendsto' lim h⟩

theorem limits_opens (pr : SigmaFrame.HasPrincipalIdeals X) :
    BooleanTopology.Limits (charge ρ) (openTopology pr).opens (openTopology pr).opens := by
  apply charge_limits
  intro f a
  choose u e using (show ∀ n, ∃ x, Clopen.ofOpenSub x = f n from a)
  refine ⟨_,Set.mem_range_self (f := Clopen.ofOpenSub) (σSup u),?_⟩
  rw [Clopen.ofOpenSub_elt,openSub_σSup,SigmaSublocale.iSup_eq_sSup]
  exact iSup_congr (fun i => congrArg Clopen.elt (e i))

end

theorem charge_strict {μ : SigmaValuation X} [IsFiniteValuation μ] (fit : IsFitted X)
    (faith : Random.IsFaithful μ) :
    BooleanTopology.Price (charge (μ.outerSubValuation fit)) where
  bot := by change (μ.outerSub ⊥).toReal = 0; rw [μ.outerSub_bot,ENNReal.toReal_zero]
  strict := by
    intro a b h
    have t (A) := ne_top_of_le_ne_top (μ.measure_ne_top _) (μ.outerSub_le_top A)
    apply (ENNReal.toReal_lt_toReal (t a.elt) (t b.elt)).mpr
    exact lt_of_le_of_ne (μ.outerSub_mono h.le) (fun e => h.ne (Clopen.ext
      (faith.eq_of_complemented fit ⟨_,a.isCompl'⟩ ⟨_,b.isCompl'⟩ h.le e)))
  modular a b := by
    let ρ := μ.outerSubValuation fit
    have t (A) := ne_top_of_le_ne_top (μ.measure_ne_top _) (μ.outerSub_le_top A)
    change (μ.outerSub (a.elt ⊔ b.elt)).toReal + (μ.outerSub (a.elt ⊓ b.elt)).toReal =
      (μ.outerSub a.elt).toReal + (μ.outerSub b.elt).toReal
    rw [← ENNReal.toReal_add (t _) (t _),← ENNReal.toReal_add (t _) (t _)]
    exact congrArg ENNReal.toReal (ρ.modular _ _).symm

end SigmaSublocale
end
