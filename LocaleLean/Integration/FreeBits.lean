/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.BlockCodes
import LocaleLean.Integration.CountableHitTests

/-! # Removing a countably testable element using only the spare bits

A small open in the unused coordinates can cover any region that
admits countable subcovers. This keeps every unused-block argument
valid on the remaining closed region.
-/

open scoped ENNReal
namespace CantorSpace.NullPieces.BlockCodes
open SigmaSublocale SigmaCompleteLattice LocaleLean.Integration NoAlarm Toggle Order
noncomputable section
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale X
local notation "μ" => randomValuation
local notation "Ω" => (ℕ → Bool)
local notation "R" => Set ℕ

def Fixed (u : X) : Prop := ∀ n, ∀ i ∈ slot n, flip {i} u = u

def spare (k : ℕ) : ℕ := Nat.pair 0 (k+2)

theorem spare_injective : Function.Injective spare := by
  intro i j l
  exact Nat.add_right_cancel (Nat.pair_eq_pair.mp l).2

theorem spare_free (k n : ℕ) : spare k ∉ slot n := by
  intro a
  obtain ⟨j,r,e⟩ := Finset.mem_image.mp a
  obtain ⟨rfl,h⟩ := Nat.pair_eq_pair.mp e
  have := Finset.mem_range.mp r
  omega

open Classical in
def extend (s : Finset ℕ) (x : s → Bool) : Ω :=
  fun i => if h : i ∈ s then x ⟨i,h⟩ else false

theorem all_cylinders (s : Finset ℕ) (w : X)
    (h : ∀ x : Ω, randomMap (cylinder s x).elt ≤ w) : ⊤ ≤ w := by
  classical
  let F (x : s → Bool) := (cylinder s (extend s x)).elt
  have t : Finset.univ.sup F = ⊤ := by
    apply top_unique
    intro x _
    apply Finset.le_sup (f := F) (Finset.mem_univ (fun i : s => x i.val))
    apply (mem_cylinder _ _ _).mpr
    intro i m
    simp [extend,m]
  have l (T : Finset (s → Bool)) : randomMap (T.sup F) ≤ w := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert i t _ ih =>
      rw [Finset.sup_insert,randomMap.map_sup]
      exact sup_le (h _) ih
  simpa only [t,randomMap.map_top] using l Finset.univ

theorem free_cylinder (k : ℕ) (x : Ω) :
    Fixed (randomMap (cylinder ((Finset.range k).image spare) x).elt) := by
  intro n i h
  let s := (Finset.range k).image spare
  change randomMap (TopologicalSpace.Opens.comap (bits {i}) (cylinder s x).elt) = randomMap _
  apply congrArg randomMap
  ext y
  change bits {i} y ∈ (cylinder s x).elt ↔ y ∈ (cylinder s x).elt
  rw [mem_cylinder,mem_cylinder]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro m
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp m
  have d : spare a ≠ i := fun e => spare_free a n (e ▸ h)
  simp [bits_apply,d]

theorem free_hit (k : ℕ) {W : L} (t : W ≠ ⊥) :
    ∃ v : X, Fixed v ∧ (μ) v = (2⁻¹ : ℝ≥0∞) ^ k ∧ ¬ Disjoint (openSub v) W := by
  let s := (Finset.range k).image spare
  have p : ∃ x, ¬ Disjoint (openSub (randomMap (cylinder s x).elt)) W := by
    by_contra! d
    obtain ⟨u,e⟩ := greatest_zero random_basis.principalIdeals W
    have top : ⊤ ≤ u := by
      apply all_cylinders s
      intro x
      have l := (openSub_isCompl_closedSub _).le_right_iff.mpr (d x).symm
      apply (e _).mp
      apply l
      change ⊥ ⊔ _ = _ ⊔ _
      simp
    exact t (bot_unique fun a b _ => W.rel_of_rel_bot_top ((e _).mpr top) a b)
  obtain ⟨x,d⟩ := p
  exact ⟨_,free_cylinder k x,by rw [randomValuation_map,cylinder_probability,
    Finset.card_image_of_injective _ spare_injective,Finset.card_range],d⟩

/-- A small open invariant under all block flips covers any one
region admitting countable subcovers. -/
theorem free_cover {K : L} (h : HasCountableSubcover K) :
    ∃ v : X, Fixed v ∧ (μ) v ≤ (2⁻¹ : ℝ≥0∞) ^ 2 ∧ K ≤ openSub v := by
  classical
  by_cases n : K = ⊥
  · exact ⟨⊥,fun _ _ _ => (Toggle.flip _).map_bot,by simp, n.le.trans bot_le⟩
  obtain ⟨W,t⟩ := (countable_hits_iff random_basis n).mp h
  have e (i) : (W i).elt ≠ ⊥ := fun z => (t K).mp le_rfl i (by rw [z]; simp)
  choose v f p s using fun i => free_hit (i+3) (e i)
  refine ⟨σSup v,fun j a q => ?_,(TailLaw.countable_subadditive _ μ).trans ?_,
    (t _).mpr fun i d => s i (d.mono_left (openSub_mono (le_σSup _ i)))⟩
  · rw [(Toggle.flip _).map_σSup]
    exact congrArg σSup (funext fun i => f i j a q)
  simp_rw [p,pow_add]
  rw [ENNReal.tsum_mul_right,ENNReal.tsum_geometric_two,show (3:ℕ) = 1+2 by rfl,pow_add,
    pow_one,←mul_assoc,ENNReal.mul_inv_cancel] <;> norm_num

end
end CantorSpace.NullPieces.BlockCodes
