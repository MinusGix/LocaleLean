/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CoinCopies

/-! # A countably directed union of random-coin sublogics

The intrinsic condition that all countable lists of observations fit
in measured copies is equivalent to regularity, pointlessness and a
faithful probability. Every countable family of copies factors through
a common copy.
-/

open SigmaValuation SigmaCompleteLattice LocaleLean.Integration
noncomputable section
namespace CantorSpace
open NullPieces NoAlarm
variable {Y : Type*} [SigmaFrame Y] {ν : SigmaValuation Y}
local notation "X" => RandomOpens
namespace CoinCopy
variable {c d : CoinCopy ν} {ι : Type*}

theorem Covers.list (h : Covers ν) [Countable ι] (f : ι → Y) :
    ∃ c : CoinCopy ν, Set.range f ⊆ Set.range c.j := by
  obtain ⟨v,e⟩ := ((Set.countable_range f).insert ⊥).exists_eq_range (Set.insert_nonempty _ _)
  obtain ⟨c,k⟩ := h v
  exact ⟨c,fun _ m => (Set.range_subset_iff.mpr k) (e.subset (Set.mem_insert_of_mem _ m))⟩

theorem Covers.pair (h : Covers ν) (x y : Y) :
    ∃ (c : CoinCopy ν) (u v : X), c.j u = x ∧ c.j v = y := by
  obtain ⟨c,k⟩ := h (fun i => if i = 0 then x else y)
  obtain ⟨u,p⟩ := k 0
  obtain ⟨v,q⟩ := k 1
  exact ⟨c,u,v,by simpa using p,by simpa using q⟩

theorem Covers.faithful (h : Covers ν) : Random.IsFaithful ν := by
  intro x y l q
  obtain ⟨c,u,v,rfl,rfl⟩ := h.pair x y
  rw [c.price,c.price] at q
  exact congrArg c.j (randomValuation_faithful _ _ ((c.order u v).mp l) q)

theorem Covers.probability (h : Covers ν) : IsProbabilityValuation ν := by
  obtain ⟨c,_⟩ := h.one ⊥
  constructor
  rw [← c.j.map_top,c.price,IsProbabilityValuation.measure_top]

theorem covers_iff :
    Covers ν ↔ IsProbabilityValuation ν ∧ Random.IsFaithful ν ∧
      IsRegularσFrame Y ∧ ∀ A : SigmaSublocale Y, ¬ IsAtom A :=
  ⟨fun h => ⟨h.probability,h.faithful,h.regular,h.pointless⟩,
    by rintro ⟨_,f,r,a⟩; exact covers f r a⟩

theorem le_of_basis {b : ℕ → X}
    (k : ∀ u v : X, (∀ i, b i ≤ u → b i ≤ v) → u ≤ v)
    (h : ∀ i, c.j (b i) ∈ Set.range d.j) : c ≤ d := by
  classical
  choose f g using h
  apply le_iff.mpr
  intro u
  let s i := if b i ≤ u then b i else ⊥
  have e : σSup s = u := by
    refine le_antisymm (σSup_le _ _ fun i => ?_) (k _ _ fun i p => ?_)
    · unfold s
      split_ifs
      · assumption
      exact bot_le
    simpa only [s,ite_eq_left p] using le_σSup s i
  refine ⟨σSup (fun i => if b i ≤ u then f i else ⊥),?_⟩
  refine Eq.trans ?_ (congrArg c.j e)
  rw [d.j.map_σSup,c.j.map_σSup]
  apply congrArg σSup
  funext i
  unfold s
  split_ifs
  · exact g i
  rw [d.j.map_bot,c.j.map_bot]

/-- Countably many copies have a common refinement. -/
theorem Covers.upper (h : Covers ν) [Countable ι] (a : ι → CoinCopy ν) :
    ∃ d : CoinCopy ν, ∀ i, a i ≤ d := by
  obtain ⟨b,t⟩ := random_basis
  obtain ⟨d,k⟩ := h.list (fun p : ι × ℕ => (a p.1).j (b p.2))
  exact ⟨d,fun i => le_of_basis t fun n => k (Set.mem_range_self (i,n))⟩

theorem Covers.common (h : Covers ν) (c d : CoinCopy ν) :
    ∃ e : CoinCopy ν, c ≤ e ∧ d ≤ e := by
  obtain ⟨e,k⟩ := h.upper (fun b : Bool => if b then c else d)
  exact ⟨e,k true,k false⟩

/-- A terminal copy exists precisely for the countably based case. -/
theorem Covers.terminal_iff (h : Covers ν) :
    (∃ c : CoinCopy ν, Function.Surjective c.j) ↔ SigmaFrame.HasCountableBasis Y := by
  refine ⟨by rintro ⟨c,k⟩; exact random_basis.image c.j k,?_⟩
  intro b
  let := h.probability
  obtain ⟨e,t⟩ := ClopenCuts.classification randomValuation_faithful h.faithful
    (by rw [IsProbabilityValuation.measure_top,IsProbabilityValuation.measure_top])
    no_atoms h.pointless random_basis b random_clopen_cover
    ((regular_iff_clopen h.faithful).mp h.regular)
  exact ⟨⟨e.toSigmaFrameHom,fun x => (t x).symm⟩,e.surjective⟩

end CoinCopy
end CantorSpace
end
