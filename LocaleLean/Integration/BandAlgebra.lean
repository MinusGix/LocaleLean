/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.BandProjection

/-! # Complete Boolean algebra of bands of finite laws

The meet is intersection and the complement is singularity. For a
binary join the component singular to the first band belongs to the
second band. This gives distributivity without any approximation.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
variable {X : Type*} [SigmaFrame X]
  {μ ν ρ τ : FiniteLaw X} {A B : SigmaSublocale X}

/-- A family of finite laws closed under double singular complement. -/
structure Band (X : Type*) [SigmaFrame X] where
  carrier : Set (FiniteLaw X)
  closed : band carrier = carrier

namespace Band
variable {U V W : Band X} {H : Set (FiniteLaw X)}

instance : SetLike (Band X) (FiniteLaw X) where
  coe := carrier
  coe_injective := by rintro ⟨a,h⟩ ⟨b,k⟩ rfl; rfl

instance : PartialOrder (Band X) := .ofSetLike _

theorem fixed (U : Band X) : band U.carrier = U.carrier := U.closed

def generate (H : Set (FiniteLaw X)) : Band X := ⟨band H,band_band H⟩

theorem generate_le : generate H ≤ U ↔ H ⊆ U :=
  ⟨fun l => (le_band H).trans l,fun l => (band_mono l).trans U.fixed.le⟩

theorem single_le : generate {μ} ≤ U ↔ μ ∈ U :=
  generate_le.trans Set.singleton_subset_iff

theorem zero (U : Band X) : (0 : FiniteLaw X) ∈ U := U.fixed.le (perp_zero _)

theorem down (m : μ ∈ U) (l : ν ≤ μ) : ν ∈ U :=
  U.fixed.le (perp_down (U.fixed.ge m) l)

theorem ac (m : μ ∈ U) (l : ν.AC μ) : ν ∈ U :=
  U.fixed.le (perp_ac (U.fixed.ge m) l)

theorem add (m : μ ∈ U) (k : ν ∈ U) : μ + ν ∈ U :=
  U.fixed.le (perp_add (U.fixed.ge m) (U.fixed.ge k))

instance : InfSet (Band X) := ⟨fun S =>
  ⟨{μ | ∀ U ∈ S, μ ∈ U},Set.Subset.antisymm
    (fun _ m U h => U.fixed.le
      (band_mono (H := {μ | ∀ V ∈ S, μ ∈ V}) (fun _ a => a U h) m)) (le_band _)⟩⟩

instance : CompleteLattice (Band X) := completeLatticeOfInf _ fun _ =>
  ⟨fun U h _ m => m U h,fun _ k _ m _ h => k h m⟩

theorem mem_inf : μ ∈ U ⊓ V ↔ μ ∈ U ∧ μ ∈ V := by
  rw [← single_le,le_inf_iff,single_le,single_le]

theorem mem_bot : μ ∈ (⊥ : Band X) ↔ μ = 0 := by
  refine ⟨fun k => ?_,fun e => e.symm ▸ zero _⟩
  exact band_zero (show μ ∈ band ∅ from
    (show (⊥ : Band X) ≤ generate ∅ from bot_le) k) (by simp [perp])

theorem mem_top (μ : FiniteLaw X) : μ ∈ (⊤ : Band X) := single_le.mp le_top

instance : Compl (Band X) := ⟨fun U => ⟨perp U.carrier,perp_band U.carrier⟩⟩

theorem mem_compl : μ ∈ Uᶜ ↔ ∀ ν ∈ U, μ.Singular ν := Iff.rfl

theorem disjoint_zero (a : μ ∈ U) (b : μ ∈ Uᶜ) : μ = 0 := band_zero (U.fixed.ge a) b

theorem mem_compl_sup : μ ∈ (U ⊔ V)ᶜ ↔ μ ∈ Uᶜ ∧ μ ∈ Vᶜ := by
  have l (W : Band X) : μ ∈ Wᶜ ↔ W ≤ (generate {μ})ᶜ := by
    have eq : ((generate {μ})ᶜ).carrier = perp {μ} := perp_band _
    change _ ↔ W.carrier ⊆ ((generate {μ})ᶜ).carrier
    rw [eq]
    exact ⟨fun m ν k ρ h => by rw [Set.mem_singleton_iff.mp h]; exact (m ν k).symm,
      fun m ν k => (m k μ rfl).symm⟩
  rw [l,sup_le_iff,← l,← l]

theorem in_proj (U : Band X) (μ : FiniteLaw X) : proj U μ ∈ U := U.fixed.le (proj_mem _ _)

theorem sum (U : Band X) (μ : FiniteLaw X) : proj U μ + proj (Uᶜ).carrier μ = μ := proj_perp U μ

theorem remainder (h : μ ∈ U ⊔ V) : proj (Uᶜ).carrier μ ∈ V := by
  have a : proj (Vᶜ).carrier (proj (Uᶜ).carrier μ) = 0 := disjoint_zero
    (down h ((proj_le _ _).trans (proj_le _ _)))
    (mem_compl_sup.mpr ⟨down (in_proj _ _) (proj_le _ _),in_proj _ _⟩)
  have b := sum V (proj (Uᶜ).carrier μ)
  rw [a,add_zero] at b
  exact b ▸ in_proj _ _

theorem mem_sup : μ ∈ U ⊔ V ↔ ∃ ρ ∈ U, ∃ τ ∈ V, ρ + τ = μ := by
  refine ⟨fun k => ⟨_,in_proj _ _,_,remainder k,sum _ _⟩,?_⟩
  rintro ⟨ρ,a,τ,b,rfl⟩
  exact add ((show U ≤ U ⊔ V from le_sup_left) a) ((show V ≤ U ⊔ V from le_sup_right) b)

instance : CompleteBooleanAlgebra (Band X) where
  le_sup_inf U V W _ h :=
    mem_sup.mpr ⟨_,in_proj U _,_,mem_inf.mpr
      ⟨remainder (mem_inf.mp h).1,remainder (mem_inf.mp h).2⟩,sum _ _⟩
  inf_compl_le_bot _ _ h :=
    mem_bot.mpr (disjoint_zero (mem_inf.mp h).1 (mem_inf.mp h).2)
  top_le_sup_compl U _ _ := mem_sup.mpr ⟨_,in_proj U _,_,in_proj _ _,sum _ _⟩
  le_top _ := le_top
  bot_le _ := bot_le

end Band
end SigmaValuation.FiniteLaw
end
