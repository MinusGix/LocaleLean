/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.MovingCoordinates
import LocaleLean.Integration.OutsideProbability

/-! # Exactly which coordinate groups determine the fair law?

Every orbit must be infinite. A finite orbit gives a second invariant
probability which is itself faithful.
-/

open scoped ENNReal
open Order SigmaValuation SigmaSublocale SigmaCompleteLattice LocaleLean.Integration
noncomputable section
namespace CantorSpace.NullPieces
open NoAlarm Toggle
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale X
local notation "μ" => randomValuation
namespace Coordinates
local notation "Ω" => (ℕ → Bool)

theorem tilt {B : X} (nz : B ≠ ⊥) (p : B ≠ ⊤) :
    ∃ ν : SigmaValuation X, IsProbabilityValuation ν ∧ Random.IsFaithful ν ∧ ν ≠ μ ∧
      ∀ e, perm e B = B → ∀ u, ν (perm e u) = ν u := by
  let : IsFiniteValuation ((μ).restrict B) := ⟨(μ).measure_ne_top _⟩
  let a := Random.sumLaw (μ) ((μ).restrict B)
  have app (u) : a u = (μ) u + (μ) (B ⊓ u) := rfl
  have r : Random.IsFaithful a := by
    apply (Random.ran_eq_top_iff _ random_fitted).mp
    rw [Random.ran_sum (μ) random_fitted,(Random.ran_eq_top_iff _ random_fitted).mpr
      randomValuation_faithful,top_sup_eq]
  have t : a ⊤ = 1 + (μ) B := by rw [app,IsProbabilityValuation.measure_top,inf_top_eq]
  have z : a ⊤ ≠ 0 := t.trans_ne (by simp)
  refine ⟨a.normalize,a.normalize_probability z,fun x y l q => ?_,fun e => ?_,fun d v u => ?_⟩
  · exact r _ _ l ((ENNReal.mul_right_inj (ENNReal.inv_ne_zero.mpr (a.measure_ne_top _))
      (ENNReal.inv_ne_top.mpr z)).mp q)
  · have b : (μ) B ≠ 0 := fun h =>
      nz (randomValuation_faithful _ _ bot_le ((μ).map_bot.trans h.symm)).symm
    have h : (a ⊤)⁻¹ * a B = (μ) B := congrArg (fun ν : SigmaValuation X => ν B) e
    have u := congrArg (fun r => a ⊤ * r) h
    rw [← mul_assoc,ENNReal.mul_inv_cancel z (a.measure_ne_top _),one_mul,app,inf_idem,t,
      ← two_mul] at u
    have y := (ENNReal.mul_left_inj b ((μ).measure_ne_top _)).mp u
    rw [← one_add_one_eq_two] at y
    exact p (randomValuation_faithful _ _ le_top
      (((ENNReal.add_right_inj (by simp)).mp y).symm.trans IsProbabilityValuation.measure_top.symm))
  change (a ⊤)⁻¹ * a (perm d u) = (a ⊤)⁻¹ * a u
  congr 1
  rw [app,app,perm_price,← v,← (perm d).map_inf,perm_price,v]

/-- Simultaneous success on a finite orbit. -/
def heads (s : Finset ℕ) := randomMap (cylinder s (fun _ => true)).elt

theorem perm_heads (s : Finset ℕ) (e : Equiv.Perm ℕ) :
    perm e (heads s) = heads (s.image e) := by
  change randomMap (readOpens e _) = randomMap _
  apply congrArg randomMap
  ext x
  change read e x ∈ (cylinder s (fun _ => true)).elt ↔ _
  simp [read]

theorem heads_ne (s : Finset ℕ) (h : s.Nonempty) : heads s ≠ ⊥ ∧ heads s ≠ ⊤ := by
  have e : (μ) (heads s) = (2 : ℝ≥0∞)⁻¹ ^ s.card :=
    (randomValuation_map _).trans (cylinder_probability _ _)
  constructor
  · intro k
    rw [k,(μ).map_bot] at e
    exact pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by simp)) e.symm
  intro k
  rw [k,IsProbabilityValuation.measure_top] at e
  exact (pow_lt_one₀ bot_le (show (2 : ℝ≥0∞)⁻¹ < 1 by norm_num)
    (Finset.card_pos.mpr h).ne').ne e.symm

variable (G : Subgroup (Equiv.Perm ℕ))

def orbit (i : ℕ) := Set.range fun e : G => e.val i

theorem infinite_move {i : ℕ} (h : (orbit G i).Infinite) (n : ℕ) :
    ∃ e ∈ G, n ≤ e i := by
  by_contra! k
  exact h ((Set.finite_Iio n).subset (by rintro _ ⟨e,rfl⟩; exact k _ e.property))

theorem finite_orbit_law {i : ℕ} (h : (orbit G i).Finite) :
    ∃ ν : SigmaValuation X, IsProbabilityValuation ν ∧ Random.IsFaithful ν ∧ ν ≠ μ ∧
      ∀ e ∈ G, ∀ u, ν (perm e u) = ν u := by
  let s := h.toFinset
  have mem (j : ℕ) : j ∈ s ↔ j ∈ orbit G i := h.mem_toFinset
  have nonempty : s.Nonempty := ⟨i,(mem _).mpr ⟨1,rfl⟩⟩
  obtain ⟨ν,p,a,n,m⟩ := tilt (heads_ne s nonempty).1 (heads_ne s nonempty).2
  refine ⟨ν,p,a,n,fun e k => m _ ?_⟩
  rw [perm_heads]
  apply congrArg heads
  ext j
  rw [Finset.mem_image,mem]
  constructor
  · rintro ⟨x,r,rfl⟩
    obtain ⟨g,rfl⟩ := (mem x).mp r
    exact ⟨(⟨e,k⟩ : G) * g,rfl⟩
  rintro ⟨g,rfl⟩
  exact ⟨_,(mem _).mpr ⟨(⟨e,k⟩ : G)⁻¹ * g,rfl⟩,e.apply_symm_apply _⟩

theorem orbit_criterion :
    (∀ ν : SigmaValuation X, IsProbabilityValuation ν →
      (∀ e ∈ G, ∀ u, ν (perm e u) = ν u) → ν = μ) ↔
    ∀ i, (orbit G i).Infinite := by
  constructor
  · intro k i h
    obtain ⟨ν,p,_,n,m⟩ := finite_orbit_law G h
    exact n (k ν p m)
  intro h ν p m
  apply mobile_fair IsProbabilityValuation.measure_top
  intro i n
  obtain ⟨e,t,k⟩ := infinite_move G (h i) n
  exact ⟨e,k,m e t⟩

end Coordinates
end CantorSpace.NullPieces
end
