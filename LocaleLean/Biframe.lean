/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.SigmaFrameHom
import Mathlib.Order.CompleteBooleanAlgebra

/-!
# Manuell §1.9 — Biframes and σ-biframes

A *biframe* `L = (L₀, L₁, L₂)` is a frame `L₀` together with two subframes
`L₁, L₂ ⊆ L₀` such that `L₁ ∪ L₂` generates `L₀`. A *biframe homomorphism*
is a frame hom on total parts that restricts to each subframe.

For our σ-frame setting, Manuell also defines a *σ-biframe* `A = (A₀, A₁, A₂)`
of σ-frames where `A₁, A₂` are sub-σ-frames of `A₀` together generating `A₀`.

We provide the basic structures here (without the "generates" condition,
which we package as a separate `Biframe.IsGenerating` predicate to be
discharged when constructing concrete biframes). Categorical/structural
properties (compactness, strong inclusions, biframe compactifications,
biframe of cozeros) are deferred — only needed for §3.

## References

* Manuell, *Congruence frames of frames and κ-frames*, §1.9.
-/

universe u

/-- A *biframe*: frame `L₀` plus two subframes `L₁, L₂` (as `Set L₀`-membership
predicates closed under finite meet, arbitrary join, ⊤, ⊥). The "generating"
condition `⟨L₁ ∪ L₂⟩ = L₀` is packaged separately as `IsGenerating`. -/
structure Biframe where
  total : Type u
  [frame : Order.Frame total]
  inFirst : Set total
  inSecond : Set total
  first_top_mem : (⊤ : total) ∈ inFirst
  first_bot_mem : (⊥ : total) ∈ inFirst
  first_inf_mem : ∀ ⦃a b⦄, a ∈ inFirst → b ∈ inFirst → a ⊓ b ∈ inFirst
  first_sSup_mem : ∀ ⦃S : Set total⦄, S ⊆ inFirst → sSup S ∈ inFirst
  second_top_mem : (⊤ : total) ∈ inSecond
  second_bot_mem : (⊥ : total) ∈ inSecond
  second_inf_mem : ∀ ⦃a b⦄, a ∈ inSecond → b ∈ inSecond → a ⊓ b ∈ inSecond
  second_sSup_mem : ∀ ⦃S : Set total⦄, S ⊆ inSecond → sSup S ∈ inSecond

attribute [instance] Biframe.frame

namespace Biframe

instance : CoeSort Biframe (Type u) := ⟨total⟩

end Biframe

/-! ### σ-biframes -/

/-- A *σ-biframe*: σ-frame `A₀` with two sub-σ-frames `A₁, A₂`. -/
structure σBiframe where
  total : Type u
  [sigmaFrame : SigmaFrame total]
  inFirst : Set total
  inSecond : Set total
  first_top_mem : (⊤ : total) ∈ inFirst
  first_bot_mem : (⊥ : total) ∈ inFirst
  first_inf_mem : ∀ ⦃a b⦄, a ∈ inFirst → b ∈ inFirst → a ⊓ b ∈ inFirst
  first_σSup_mem : ∀ ⦃f : ℕ → total⦄, (∀ n, f n ∈ inFirst) →
    SigmaCompleteLattice.σSup f ∈ inFirst
  second_top_mem : (⊤ : total) ∈ inSecond
  second_bot_mem : (⊥ : total) ∈ inSecond
  second_inf_mem : ∀ ⦃a b⦄, a ∈ inSecond → b ∈ inSecond → a ⊓ b ∈ inSecond
  second_σSup_mem : ∀ ⦃f : ℕ → total⦄, (∀ n, f n ∈ inSecond) →
    SigmaCompleteLattice.σSup f ∈ inSecond

attribute [instance] σBiframe.sigmaFrame

namespace σBiframe

instance : CoeSort σBiframe (Type u) := ⟨total⟩

end σBiframe

/-! ### Biframe homomorphisms -/

/-- A biframe homomorphism: a frame hom `f₀` on total parts mapping each
subframe into the corresponding subframe of the codomain. -/
structure BiframeHom (L M : Biframe) where
  toFun : L → M
  map_inf' : ∀ a b, toFun (a ⊓ b) = toFun a ⊓ toFun b
  map_sSup' : ∀ S : Set L, toFun (sSup S) = sSup (toFun '' S)
  map_inFirst : ∀ ⦃a⦄, a ∈ L.inFirst → toFun a ∈ M.inFirst
  map_inSecond : ∀ ⦃a⦄, a ∈ L.inSecond → toFun a ∈ M.inSecond

/-- σ-biframe homomorphism. -/
structure σBiframeHom (A B : σBiframe) where
  toFun : A → B
  map_inf' : ∀ a b, toFun (a ⊓ b) = toFun a ⊓ toFun b
  map_top' : toFun ⊤ = ⊤
  map_bot' : toFun ⊥ = ⊥
  map_σSup' : ∀ f : ℕ → A,
    toFun (SigmaCompleteLattice.σSup f) =
      SigmaCompleteLattice.σSup (fun n => toFun (f n))
  map_inFirst : ∀ ⦃a⦄, a ∈ A.inFirst → toFun a ∈ B.inFirst
  map_inSecond : ∀ ⦃a⦄, a ∈ A.inSecond → toFun a ∈ B.inSecond
