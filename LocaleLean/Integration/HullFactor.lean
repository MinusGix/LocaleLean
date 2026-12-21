/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.DeterminingMaps

/-! # The universal property of refinements inside a fixed hull

An observation determines dominated laws exactly when the observation
triangle into the measured hull closes. Its factor is unique. If the
refinement is faithful the factor embeds its reports into that hull.
-/

open scoped LocaleIntegral ENNReal
namespace LocaleLean.Integration.Conditioning
open SigmaValuation SignedLayer SigmaCompleteLattice
open SigmaSublocale (IsFitted)
noncomputable section
universe u
variable {X Y Z : Type u} [SigmaFrame X] [SigmaFrame Y] [SigmaFrame Z]
  {μ : SigmaValuation X} {ν : SigmaValuation Y} {ρ : SigmaValuation Z}

/-- Maps over the old reports into a faithful space are forced. -/
theorem Determining.hom_ext {b : X →σ Y} (d : Determining b ν)
    (faith : Random.IsFaithful ρ) {k l : Y →σ Z}
    (km : ∀ V, ρ (k V) = ν V) (lm : ∀ V, ρ (l V) = ν V)
    (eq : ∀ U, k (b U) = l (b U)) : k = l := by
  have agree (V W) : ρ (W ⊓ k V) = ρ (W ⊓ l V) := by
    have e := d ((ρ.restrict W).map k) ((ρ.restrict W).map l)
      (fun A => (ρ.mono inf_le_right).trans_eq (km A))
      (fun A => (ρ.mono inf_le_right).trans_eq (lm A))
      (fun U => by rw [map_apply, map_apply, eq])
    exact DFunLike.congr_fun e V
  apply DFunLike.ext
  intro V
  have a := agree V (k V)
  have z := agree V (l V)
  rw [inf_idem] at a z
  rw [inf_comm] at z
  exact (faith _ _ inf_le_left a.symm).symm.trans (faith _ _ inf_le_right z)

variable [IsFiniteValuation μ] [IsFiniteValuation ν]
  (fit : IsFitted X) (fy : IsFitted Y) (b : X →σ Y) (hm : ∀ U, ν (b U) = μ U)

include fy in
/-- A measured triangle into the original hull makes the old tests
determining, even when tests are identified by the factor. -/
theorem determining_of_factor (i : Y →σ Hull μ fit) (ib : ∀ U, i (b U) = embed μ fit U)
    (im : ∀ V, mass μ fit (i V) = ν V) : Determining b ν := by
  apply DeterminesClasses.determining fy
  intro x y e
  apply pullClass_injective fy i im
  apply hull_classes fit
  intro U
  have h (t : L¹ₗ ν) : (pullClass fy i im t).integralOn (i (b U)) = t.integralOn (b U) := by
    rw [← expect_on fy i im, expect_pull]
  rw [← ib, h, h, e]

include fy hm in
theorem determining_iff_factor :
    Determining b ν ↔ ∃! i : Y →σ Hull μ fit,
      (∀ U, i (b U) = embed μ fit U) ∧ ∀ V, mass μ fit (i V) = ν V := by
  refine ⟨fun d => ?_, fun ⟨i, ⟨ib, im⟩, _⟩ => determining_of_factor fit fy b i ib im⟩
  obtain ⟨inj, onto⟩ := extend_bijective fit fy b hm d
  choose f hf using fun V => onto (embed ν fy V)
  let i : Y →σ Hull μ fit := {
    toFun := f
    map_inf' := fun V W => inj (by rw [hf, map_inf, map_inf, hf, hf])
    map_top' := inj (by rw [hf, SigmaFrameHom.map_top, SigmaFrameHom.map_top])
    map_bot' := inj (by rw [hf, SigmaFrameHom.map_bot, SigmaFrameHom.map_bot])
    map_σSup' := fun a => inj (by
      rw [hf, SigmaFrameHom.map_σSup, SigmaFrameHom.map_σSup, funext (fun n => hf (a n))]) }
  have ib (U) : i (b U) = embed μ fit U := inj ((hf _).trans (extend_embed fit fy b hm U).symm)
  have im (V) : mass μ fit (i V) = ν V := by
    change mass μ fit (f V) = ν V
    rw [← extend_mass fit fy b hm, hf, mass_embed]
  exact ⟨i, ⟨ib, im⟩, fun l p => d.hom_ext (faithful μ fit) p.2 im
    fun U => (p.1 U).trans (ib U).symm⟩

include fit fy hm in
theorem determining_iff_covers (faith : Random.IsFaithful ν) :
    Determining b ν ↔ CoversOutside b ν := by
  refine ⟨fun d A ε he => ?_, determines_of_cover b⟩
  obtain ⟨i, ⟨ib, im⟩, _⟩ := (determining_iff_factor fit fy b hm).mp d
  obtain ⟨U, cover, small⟩ := hull_cover fit (i A) he
  refine ⟨U, measured_injective faith i im ?_, ?_⟩
  · rw [i.map_sup, ib, i.map_top, cover]
  rw [← im, map_inf, ib]
  exact small

end
end LocaleLean.Integration.Conditioning
