/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RarePaths

/-! # Simultaneous avoidance and separation over a common bound

If K is relatively rare at each factor of a countable meet Y, then
countably many parts of K rare at Y can be avoided by closed cuts of Y.
One can arrange continuum many such cuts, disjoint on K. The proof
uses neither a law, nor a global countable chain condition.
-/

open Order SigmaCompleteLattice SigmaValuation SigmaSublocale LocaleLean.Integration
noncomputable section
namespace SigmaValuation.RegularAvoidance
variable {X : Type*} [SigmaFrame X]
  (g : ClopenGenerated X) (b : SigmaFrame.HasCountableBasis X)
  {Y K : SigmaSublocale X} {u v w z : X}
local notation "L" => SigmaSublocale X
local notation "D" => (fun u : X => clearCongr (SigmaIdeal.principal u))

open Fusion

include g b

theorem branches (R : ℕ → L) (r : ∀ i, RareAt (R i) K) (T : ℕ → L)
    (l : ∀ i, T i ≤ K) (d : ∀ i, RareAt (⨅ i, R i) (T i))
    (n : (⨅ i, R i) ≠ ⊥) :
    ∃ V : Set ℕ → X,
      (∀ s, V s ≠ ⊤ ∧ D (V s) ≤ ⨅ i, R i ∧ ∀ i, T i ≤ openSub (V s)) ∧
      ∀ s t, s ≠ t → K ≤ openSub (V s) ⊔ openSub (V t) := by
  obtain ⟨u,c,p⟩ : ∃ u, D u ≤ ⨅ i, R i ∧ u ≠ ⊤ := by
    by_contra! z
    exact n (bot_unique (le_of_clear_principal_le b fun u h =>
      (clear_bot_iff _).mpr (z _ h)))
  obtain ⟨a,-⟩ := start g (r 0) (_root_.iInf_le R 0) c p
  obtain ⟨B,base⟩ := b
  choose m h using fun i (t : Node (⨅ i, R i) K) =>
    branch g ⟨B,base⟩ t (r (Nat.unpair i).1) (B (Nat.unpair i).2) (d i) (l i)
  refine ⟨limit a m,fun s => ?_,Fusion.split a m h⟩
  obtain ⟨w,e,q⟩ := Fusion.along a m h s
  refine ⟨w,_root_.le_iInf fun i => (clear_iff _ _).mpr ?_,e⟩
  intro x k
  apply base
  intro j z
  have t := q (Nat.pair i j)
  simp only [Nat.unpair_pair] at t
  obtain ⟨v,f,o,y⟩ := t ((inf_le_inf_left _ (openSub_mono z)).trans k)
  exact ((clear_iff _ _).mp (f.trans (_root_.iInf_le R i)) _ o).trans y

/-- A countable cover of a nonempty meet has a member containing a
whole cut, provided its join is rare on each factor. -/
theorem cut_of_relative_cover (R T : ℕ → L) (r : ∀ i, RareAt (R i) (⨆ j, T j))
    (n : (⨅ i, R i) ≠ ⊥) (e : (⨅ i, R i) ≤ ⨆ j, T j) :
    ∃ i, ContainsCut (T i) (⨅ i, R i) := by
  by_contra! h
  obtain ⟨V,t,-⟩ := branches g b R r T (_root_.le_iSup T)
    (fun i => (rareAt_iff_noCut (basis_regions X)).mpr (h i)) n
  obtain ⟨w,f,l⟩ := t ∅
  have z := (clear_open_iff _ _).mp (f.trans (e.trans (_root_.iSup_le l)))
  exact w (top_unique (z ⊤ inf_le_right))

theorem cut_of_rare_cover (h : RegularMeet ℕ Y) (T : ℕ → L)
    (r : IsRare (⨆ i, T i)) (n : Y ≠ ⊥) (e : Y ≤ ⨆ i, T i) :
    ∃ i, ContainsCut (T i) Y := by
  obtain ⟨R,k,rfl⟩ := h
  exact cut_of_relative_cover g b R T (fun i => rareAt_of_regular (k i) r) n e


end SigmaValuation.RegularAvoidance
end
