/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.SigmaIdealFrame
import LocaleLean.SigmaFrame.Quotient
import LocaleLean.Congruence.Spatial

/-!
# Pullback of σ-ideals along σ-frame homs

For any σ-frame hom `f : α →σ β` and σ-ideal `I` on `β`, the preimage
`{a : α | f a ∈ I}` is a σ-ideal on `α`. Pullback always preserves primeness
(σ-frame homs preserve `⊤`, so `f ⊤ ∉ I` is automatic for proper `I`).

For the surjective σ-frame hom `mkHom Y : α →σ Y.Quotient` we additionally
have the **σ-ideal correspondence**:

  pullback : SigmaIdeal Y.Quotient ≃ {I : SigmaIdeal α | Y-saturated I}

where a σ-ideal `I` on `α` is *Y-saturated* iff `Y.rel a b → (a ∈ I ↔ b ∈ I)`,
equivalently `clearCongr I ≤ Y` in the SigmaSublocale order.

This bijection restricts to prime σ-ideals and is the key ingredient for the
sublocale form of Manuell Cor 4.12.
-/

universe u v

open SigmaCompleteLattice

namespace SigmaFrameHom

variable {α : Type u} {β : Type v} [SigmaFrame α] [SigmaFrame β]

/-- Pullback of a σ-ideal along a σ-frame hom: `{a | f a ∈ I}`. -/
def idealPullback (f : α →σ β) (I : SigmaIdeal β) : SigmaIdeal α where
  carrier := {a | f a ∈ I}
  down_closed _ _ hab hb := I.down_closed' (f.monotone hab) hb
  bot_mem := by
    show f ⊥ ∈ I
    rw [f.map_bot]; exact I.bot_mem'
  σSup_mem s hs := by
    show f (σSup s) ∈ I
    rw [f.map_σSup]
    exact I.σSup_mem' hs

@[simp] theorem mem_idealPullback {f : α →σ β} {I : SigmaIdeal β} {a : α} :
    a ∈ f.idealPullback I ↔ f a ∈ I := Iff.rfl

theorem idealPullback_mono (f : α →σ β) {I J : SigmaIdeal β} (h : I ≤ J) :
    f.idealPullback I ≤ f.idealPullback J :=
  fun _ ha => h ha

/-- The kernel σ-ideal of a σ-frame hom: `f⁻¹(⊥)`. -/
noncomputable def kernelIdeal (f : α →σ β) : SigmaIdeal α := f.idealPullback ⊥

@[simp] theorem mem_kernelIdeal {f : α →σ β} {a : α} :
    a ∈ f.kernelIdeal ↔ f a = ⊥ := by
  show f a ∈ (⊥ : SigmaIdeal β) ↔ _
  rw [SigmaIdeal.mem_bot]

/-! ### Primeness preservation under pullback -/

/-- Pullback of a prime σ-ideal along any σ-frame hom is prime (since σ-frame
homs preserve `⊤`, so `f ⊤ = ⊤ ∉ I` is automatic). -/
theorem idealPullback_isPrime (f : α →σ β) {I : SigmaIdeal β} (hI : I.IsPrime) :
    (f.idealPullback I).IsPrime where
  proper := by
    intro (h : ⊤ ∈ f.idealPullback I)
    rw [mem_idealPullback, f.map_top] at h
    exact hI.proper h
  mem_or_mem {x y} hxy := by
    rw [mem_idealPullback, f.map_inf] at hxy
    rcases hI.mem_or_mem hxy with h | h
    · left; exact h
    · right; exact h

end SigmaFrameHom

/-! ### Y-saturated σ-ideals and the quotient correspondence -/

namespace SigmaSublocale

variable {α : Type u} [SigmaFrame α]

/-- A σ-ideal `I` is *saturated by* the σ-sublocale `Y` if `Y`-related elements
have the same `I`-membership. Equivalently (at `x = ⊤`), this is the property
that fails iff some `Y`-class is "split" by `I`. -/
def SigmaIdeal.IsSaturatedBy (I : SigmaIdeal α) (Y : SigmaSublocale α) : Prop :=
  ∀ ⦃a b⦄, Y.rel a b → (a ∈ I ↔ b ∈ I)

namespace IdealQuotient

open SigmaCompleteLattice SigmaSublocale.Quotient

variable (Y : SigmaSublocale α)

/-- Pullback of σ-ideals along `mkHom Y` lands among `Y`-saturated ideals. -/
theorem idealPullback_isSaturated (J : SigmaIdeal Y.Quotient) :
    SigmaIdeal.IsSaturatedBy ((mkHom Y).idealPullback J) Y := by
  intro a b hab
  show mkHom Y a ∈ J ↔ mkHom Y b ∈ J
  rw [show mkHom Y a = mkHom Y b from mk_eq_mk.mpr hab]

/-- Pushforward of a σ-ideal `I` under `mkHom Y`:
`{q | ∃ a ∈ I, mkHom Y a = q}`. -/
noncomputable def idealPushforward (I : SigmaIdeal α) : SigmaIdeal Y.Quotient where
  carrier := {q | ∃ a ∈ I, mkHom Y a = q}
  down_closed q q' hqq' h := by
    -- `hqq' : q ≤ q'`, `h : q' ∈ carrier`. Conclude `q ∈ carrier`.
    obtain ⟨a, haI, rfl⟩ := h
    obtain ⟨a', rfl⟩ : ∃ a', mkHom Y a' = q := Quot.exists_rep q
    -- `mkHom Y a' ≤ mkHom Y a`. Replace by `a' ⊓ a` ∈ I.
    refine ⟨a' ⊓ a, I.down_closed' inf_le_right haI, ?_⟩
    rw [(mkHom Y).map_inf]
    exact inf_eq_left.mpr hqq'
  bot_mem := ⟨⊥, I.bot_mem', (mkHom Y).map_bot⟩
  σSup_mem s hs := by
    classical
    choose a haI hfa using hs
    refine ⟨SigmaCompleteLattice.σSup a, I.σSup_mem' haI, ?_⟩
    rw [(mkHom Y).map_σSup]
    congr 1; ext n; exact hfa n

@[simp] theorem mem_idealPushforward (I : SigmaIdeal α) (q : Y.Quotient) :
    q ∈ idealPushforward Y I ↔ ∃ a ∈ I, mkHom Y a = q := Iff.rfl

/-- Pulling back the pushforward of a `Y`-saturated `I` recovers `I`. -/
theorem idealPullback_idealPushforward {I : SigmaIdeal α}
    (hsat : SigmaIdeal.IsSaturatedBy I Y) :
    (mkHom Y).idealPullback (idealPushforward Y I) = I := by
  apply SetLike.ext
  intro a
  refine ⟨?_, fun ha => ⟨a, ha, rfl⟩⟩
  intro h
  rw [SigmaFrameHom.mem_idealPullback] at h
  obtain ⟨a', haI', heq⟩ := h
  -- `mkHom Y a' = mkHom Y a`, i.e., `Y.rel a' a`. Saturation lifts `a' ∈ I` to `a ∈ I`.
  exact (hsat (mk_eq_mk.mp heq)).mp haI'

/-- Pushing forward then pulling back is the identity on σ-ideals of `Y.Quotient`. -/
theorem idealPushforward_idealPullback (J : SigmaIdeal Y.Quotient) :
    idealPushforward Y ((mkHom Y).idealPullback J) = J := by
  apply SetLike.ext
  intro q
  obtain ⟨a, rfl⟩ : ∃ a, mkHom Y a = q := Quot.exists_rep q
  refine ⟨fun h => ?_, fun haJ => ⟨a, haJ, rfl⟩⟩
  obtain ⟨a', haI, heq⟩ := h
  rw [SigmaFrameHom.mem_idealPullback] at haI
  exact heq ▸ haI

/-! ### Bijection on prime σ-ideals -/

theorem idealPushforward_isPrime {I : SigmaIdeal α} (hI : I.IsPrime)
    (hsat : SigmaIdeal.IsSaturatedBy I Y) :
    (idealPushforward Y I).IsPrime where
  proper := by
    intro (h : ⊤ ∈ idealPushforward Y I)
    obtain ⟨a, haI, ha⟩ := h
    -- `mkHom Y a = ⊤`, i.e., `Y.rel a ⊤`. Saturation: `⊤ ∈ I`, contradiction.
    have : Y.rel a ⊤ := mk_eq_mk.mp ha
    exact hI.proper ((hsat this).mp haI)
  mem_or_mem {q₁ q₂} hq := by
    obtain ⟨a, rfl⟩ : ∃ a, mkHom Y a = q₁ := Quot.exists_rep q₁
    obtain ⟨b, rfl⟩ : ∃ b, mkHom Y b = q₂ := Quot.exists_rep q₂
    rw [show (mkHom Y a ⊓ mkHom Y b : Y.Quotient) = mkHom Y (a ⊓ b) from
        ((mkHom Y).map_inf a b).symm, mem_idealPushforward] at hq
    obtain ⟨c, hcI, hc⟩ := hq
    -- `mkHom Y c = mkHom Y (a ⊓ b)`, so `Y.rel c (a ⊓ b)`. Saturation: `a ⊓ b ∈ I`.
    have : a ⊓ b ∈ I := (hsat (mk_eq_mk.mp hc)).mp hcI
    rcases hI.mem_or_mem this with h | h
    · exact Or.inl ⟨a, h, rfl⟩
    · exact Or.inr ⟨b, h, rfl⟩

end IdealQuotient

end SigmaSublocale
