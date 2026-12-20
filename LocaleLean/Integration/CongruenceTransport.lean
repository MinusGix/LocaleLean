/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CongruenceTrace
import LocaleLean.SigmaSublocale.CoframeMaps

/-! # Transport of all finite observable laws by all coframe maps

A coframe map acts on finite observable laws in the reverse
direction. It need not preserve opens or countable joins. The
transport formula uses the Boolean price on every region.
-/

open scoped ENNReal
open SigmaCompleteLattice OrderDual
noncomputable section
namespace SigmaValuation.FiniteLaw
open SigmaSublocale (openSub closedSub Constructible)
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
local notation "D" => (SigmaSublocale X)ᵒᵈ
open Order (IsCoframeMap)
variable {F : SigmaSublocale X → SigmaSublocale Y} (h : IsCoframeMap F)
local notation "E" => (SigmaSublocale Y)ᵒᵈ

def congruenceMap (h : IsCoframeMap F) : D →σ E where
  toFun a := toDual (F (ofDual a))
  map_bot' := h.map_top
  map_top' := h.map_bot
  map_inf' := h.map_sup
  map_σSup' f := by
    change F (sInf (Set.range fun i => ofDual (f i))) =
      sInf (Set.range fun i => F (ofDual (f i)))
    rw [h.map_sInf,← Set.range_comp]
    rfl

include h in
theorem congruenceMap_sup (S : Set D) :
    congruenceMap h (sSup S) = sSup (congruenceMap h '' S) := by
  change F (sInf (toDual ⁻¹' S)) = sInf (toDual ⁻¹' (congruenceMap h '' S))
  rw [h.map_sInf]
  apply congrArg sInf
  ext a
  constructor
  · rintro ⟨b,m,rfl⟩
    exact ⟨toDual b,m,rfl⟩
  rintro ⟨b,m,e⟩
  exact ⟨ofDual b,m,congrArg ofDual e⟩

variable (μ : FiniteLaw Y)

def viaCongruences (μ : FiniteLaw Y) (h : IsCoframeMap F) : FiniteLaw D where
  val := {
    toFun a := μ.congruenceLaw (congruenceMap h a)
    map_bot' := by rw [SigmaFrameHom.map_bot,bot]
    monotone' := μ.congruenceLaw.mono.comp (congruenceMap h).monotone
    modular' a b := by rw [SigmaFrameHom.map_sup,SigmaFrameHom.map_inf,
      μ.congruenceLaw.val.modular]
    σcontinuous' f m := by
      rw [SigmaFrameHom.map_σSup]
      exact μ.congruenceLaw.val.σcontinuous ((congruenceMap h).monotone.comp m) }
  finite := ⟨μ.congruenceLaw.ne_top _⟩

theorem via_continuous : (μ.viaCongruences h).val.IsContinuous := by
  intro S d n
  change μ.congruenceLaw (congruenceMap h (sSup S)) = _
  rw [congruenceMap_sup]
  have m := μ.congruence_continuous _ (d.mono_comp (congruenceMap h).monotone)
    (n.image (congruenceMap h))
  rw [iSup_image] at m
  exact m

def transport (μ : FiniteLaw Y) (h : IsCoframeMap F) : FiniteLaw X :=
  (μ.viaCongruences h).onClosed

theorem transport_top : (μ.transport h) ⊤ = μ ⊤ := by
  rw [transport,onClosed_top]
  change μ.congruenceLaw (congruenceMap h ⊤) = _
  rw [SigmaFrameHom.map_top,congruence_top]

theorem transport_price (A : SigmaSublocale X) : (μ.transport h).price A = μ.price (F A) := by
  rw [price_of_congruence,transport_top,transport,congruence_unique _ (μ.via_continuous h)]
  exact (μ.price_of_congruence (F A)).symm

theorem transport_apply (x : X) : μ.transport h x = μ.price (F (openSub x)) := by
  rw [← transport_price h,price_open]

theorem transport_add (ν : FiniteLaw Y) :
    (μ + ν).transport h = μ.transport h + ν.transport h := by
  ext x
  rw [add_apply,transport_apply,transport_apply,transport_apply,price_add]

theorem transport_mono : Monotone (fun μ : FiniteLaw Y => μ.transport h) := by
  intro ν τ l
  obtain ⟨ρ,rfl⟩ := le_iff_exists.mp l
  change ν.transport h ≤ (ν + ρ).transport h
  rw [transport_add]
  exact le_sum _ _

theorem transport_pullback (f : X →σ Y) (x : X) :
    μ.transport (SigmaSublocale.coframe_pullback f) x = μ (f x) := by
  rw [transport_apply,SigmaSublocale.pullback_openSub,price_open]

theorem transport_comp {Z : Type*} [SigmaFrame Z] {G : SigmaSublocale Z → SigmaSublocale X}
    (k : IsCoframeMap G) : (μ.transport h).transport k = μ.transport (k.comp h) := by
  ext x
  rw [transport_apply,transport_price,transport_apply]
  rfl

def transportIso (e : SigmaSublocale X ≃o SigmaSublocale Y) : FiniteLaw Y ≃o FiniteLaw X where
  toFun μ := μ.transport (IsCoframeMap.of_iso e)
  invFun ν := ν.transport (IsCoframeMap.of_iso e.symm)
  left_inv μ := by ext x; rw [transport_apply,transport_price,e.apply_symm_apply,price_open]
  right_inv ν := by ext x; rw [transport_apply,transport_price,e.symm_apply_apply,price_open]
  map_rel_iff' := by
    intro μ ν
    refine ⟨fun l => ?_,fun l => transport_mono (IsCoframeMap.of_iso e) l⟩
    have i (ρ : FiniteLaw Y) :
        (ρ.transport (IsCoframeMap.of_iso e)).transport (IsCoframeMap.of_iso e.symm) = ρ := by
      ext x
      rw [transport_apply,transport_price,e.apply_symm_apply,price_open]
    exact (i μ).ge.trans ((transport_mono (IsCoframeMap.of_iso e.symm) l).trans (i ν).le)

end SigmaValuation.FiniteLaw
end
