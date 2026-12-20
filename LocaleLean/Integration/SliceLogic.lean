/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.IntervalSlices
import LocaleLean.Integration.CoinRegions

/-! # Observations on the interval presentation

Fittedness, countable bases and generation by clopens are
inherited separately by the disjoint sum of first failures.
-/

open Order SigmaSublocale SigmaCompleteLattice LocaleLean.Integration
noncomputable section
namespace SeriesOpens
variable {X : ℕ → Type*} [∀ i, SigmaFrame (X i)]

theorem generated (h : ∀ i, ClopenGenerated (X i)) : ClopenGenerated (SeriesOpens X) := by
  intro u
  choose c e using fun i => h i (u i)
  let a (n : ℕ) : Clopen (SeriesOpens X) :=
    ⟨fun i => (c i n).elt,fun i => (c i n).compl,IsCompl.of_eq
      (funext fun i => (c i n).isCompl'.inf_eq_bot)
      (funext fun i => (c i n).isCompl'.sup_eq_top)⟩
  exact ⟨a,funext e⟩

theorem one_le (i : ℕ) (x : X i) (u : SeriesOpens X) :
    one i x ≤ u ↔ x ≤ u i := by
  refine ⟨fun h => (at_one i x).ge.trans (h i),fun h j => ?_⟩
  by_cases k : i = j
  · subst j
    rwa [at_one]
  rw [apart k]
  exact bot_le

theorem based (h : ∀ i, SigmaFrame.HasCountableBasis (X i)) :
    SigmaFrame.HasCountableBasis (SeriesOpens X) := by
  choose b g using h
  let s (n : ℕ) : SeriesOpens X := one n.unpair.1 (b n.unpair.1 n.unpair.2)
  refine ⟨s,fun a u l i => g i _ _ fun j k => ?_⟩
  have t := l (Nat.pair i j)
  have p : s (Nat.pair i j) = one i (b i j) :=
    congrArg (fun v : ℕ × ℕ => one v.1 (b v.1 v.2)) (Nat.unpair_pair i j)
  rw [p,one_le,one_le] at t
  exact t k

theorem fitted (h : ∀ i, IsFitted (X i)) : IsFitted (SeriesOpens X) := by
  intro A B l
  apply regions.le_iff_le.mp
  intro i
  apply h i
  intro x hx
  let y : SeriesOpens X := fun j => if e : i = j then e ▸ x else ⊤
  have k : A ≤ openSub y := by
    apply regions.le_iff_le.mp
    intro j
    rw [regions_open]
    by_cases e : i = j
    · subst j
      simpa [y] using hx
    rw [show y j = ⊤ by simp [y,e],openSub_top]
    exact le_top
  have t := regions.monotone (l y k) i
  rwa [regions_open,show y i = x by simp [y]] at t

end SeriesOpens

namespace SigmaSublocale
universe u
variable {X : Type u} [SigmaFrame X] {A B : SigmaSublocale X}

/-- The regularity and size assumptions are passed through separately. -/
theorem interval_logic (h : RelativeTests A B) :
    ∃ (Y : Type u) (_ : SigmaFrame Y) (b : X →σ Y),
      IntervalComparison A B (pullback b) ∧ Function.Surjective (pullback b) ∧
      (IsFitted X → IsFitted Y) ∧
      (SigmaFrame.HasCountableBasis X → SigmaFrame.HasCountableBasis Y) ∧
      (ClopenGenerated X → ClopenGenerated Y) := by
  obtain ⟨c,p,rfl⟩ := h
  choose d k using p
  refine ⟨_,inferInstance,Slices.map B c d,Slices.compare B c d k,Slices.onto B c d k,?_,?_,?_⟩
  · exact fun f => SeriesOpens.fitted fun _ => Conditioning.fitted_quotient f _
  · exact fun g => SeriesOpens.based fun _ => g.quotient _
  exact fun g => SeriesOpens.generated fun _ => g.quotient _

end SigmaSublocale
end
