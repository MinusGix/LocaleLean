/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.MeasuredEmbeddings
import LocaleLean.Integration.RegularLogic

/-! # Every countable set of observations lies in a measured copy of random coins

This gives a countably directed system of copies of one measured σ-frame.
The transition maps are themselves price-preserving σ-frame embeddings.
-/

open SigmaValuation SigmaCompleteLattice LocaleLean.Integration
noncomputable section
namespace CantorSpace
open NullPieces NoAlarm
variable {Y : Type*} [SigmaFrame Y] {ν : SigmaValuation Y}
local notation "X" => RandomOpens

/-- A presentation of a sublogic by the random opens, preserving prices. -/
structure CoinCopy (ν : SigmaValuation Y) where
  j : X →σ Y
  price : ∀ x, ν (j x) = randomValuation x

namespace CoinCopy
variable {c d e : CoinCopy ν}

theorem order (c : CoinCopy ν) (u v : X) : c.j u ≤ c.j v ↔ u ≤ v := by
  refine ⟨fun l => ?_,fun k => c.j.monotone k⟩
  have m : randomValuation (u ⊓ v) = randomValuation u := by
    rw [← c.price,← c.price,c.j.map_inf,inf_eq_left.mpr l]
  exact inf_eq_left.mp (randomValuation_faithful _ _ inf_le_left m)

theorem injective (c : CoinCopy ν) : Function.Injective c.j :=
  fun u v h => le_antisymm ((c.order u v).mp h.le) ((c.order v u).mp h.ge)

instance : Preorder (CoinCopy ν) where
  le c d := Set.range c.j ⊆ Set.range d.j
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans

theorem le_iff : c ≤ d ↔ ∀ u, c.j u ∈ Set.range d.j := Set.range_subset_iff

def transition (h : c ≤ d) : X →σ X := by
  let f := fun u => (le_iff.mp h u).choose
  have k (u) : d.j (f u) = c.j u := (le_iff.mp h u).choose_spec
  exact {
    toFun := f
    map_bot' := d.injective (by rw [k,c.j.map_bot,d.j.map_bot])
    map_top' := d.injective (by rw [k,c.j.map_top,d.j.map_top])
    map_inf' := fun a b => d.injective (by rw [k,c.j.map_inf,d.j.map_inf,k,k])
    map_σSup' := fun a => d.injective (by simp only [k,c.j.map_σSup,d.j.map_σSup]) }

@[simp] theorem transition_apply (h : c ≤ d) (u : X) : d.j (transition h u) = c.j u :=
  (le_iff.mp h u).choose_spec

theorem transition_price (h : c ≤ d) (u : X) :
    randomValuation (transition h u) = randomValuation u := by
  rw [← d.price,transition_apply,c.price]

theorem transition_injective (h : c ≤ d) : Function.Injective (transition h) := by
  intro x y p
  exact c.injective (by rw [← transition_apply h,← transition_apply h,p])

@[simp] theorem transition_refl (c : CoinCopy ν) : transition (le_refl c) = SigmaFrameHom.id :=
  SigmaFrameHom.ext fun _ => c.injective (transition_apply _ _)

theorem transition_comp (h : c ≤ d) (l : d ≤ e) :
    (transition l).comp (transition h) = transition (h.trans l) := by
  apply SigmaFrameHom.ext
  intro x
  exact e.injective (by rw [SigmaFrameHom.comp_apply,transition_apply,transition_apply,
    transition_apply])

/-- Every sequence of observations occurs in the range of one copy. -/
def Covers (ν : SigmaValuation Y) :=
  ∀ v : ℕ → Y, ∃ c : CoinCopy ν, ∀ i, v i ∈ Set.range c.j

theorem covers [IsProbabilityValuation ν] (faith : Random.IsFaithful ν)
    (reg : IsRegularσFrame Y) (a : ∀ A : SigmaSublocale Y, ¬ IsAtom A) : Covers ν := by
  intro v
  obtain ⟨j,_,h,k⟩ := ClopenCuts.embedding randomValuation_faithful faith
    (by rw [IsProbabilityValuation.measure_top,IsProbabilityValuation.measure_top])
    no_atoms a random_basis random_clopen_cover faith.clopen_generated v
  exact ⟨⟨j,fun x => (h x).symm⟩,k⟩

theorem Covers.one (h : Covers ν) (y : Y) : ∃ (c : CoinCopy ν) (x : X), c.j x = y := by
  obtain ⟨c,k⟩ := h fun _ => y
  exact ⟨c,k 0⟩

theorem Covers.pointless (h : Covers ν) (A : SigmaSublocale Y) : ¬ IsAtom A :=
  no_atom_of_coin_map (h.one ⊥).choose.j A

theorem Covers.regular (h : Covers ν) : IsRegularσFrame Y := by
  apply ClopenGenerated.regular
  intro v
  obtain ⟨c,u,rfl⟩ := h.one v
  obtain ⟨f,rfl⟩ := random_clopen_cover u
  refine ⟨fun i => ⟨c.j (f i).elt,c.j (f i).compl,IsCompl.of_eq ?_ ?_⟩,
    (c.j.map_σSup _).symm⟩
  · rw [← c.j.map_inf,(f i).isCompl'.inf_eq_bot,c.j.map_bot]
  rw [← c.j.map_sup,(f i).isCompl'.sup_eq_top,c.j.map_top]

end CoinCopy
end CantorSpace
end
