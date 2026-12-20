/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CountableExtension

/-! # Which regions can be given a positive finite price?

In an unbounded valuation, a test can have positive finite price
precisely if its lower interval admits a probability. Imposing
filtered continuity at finite members corresponds to requiring
cocontinuity of this probability. Both tests are order intrinsic.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation
variable {L : Type*} [CompleteLattice L] {A B : L}

/-- Restriction as a valuation on a different lattice. -/
def interval (ρ : SigmaValuation L) (A : L) : SigmaValuation (Set.Iic A) where
  toFun x := ρ x.val
  map_bot' := ρ.map_bot
  monotone' := fun _ _ h => ρ.mono h
  modular' _ _ := ρ.modular _ _
  σcontinuous' f m := by
    change ρ ((⨆ i, f i).val) = ⨆ i, ρ (f i).val
    rw [Set.Iic.coe_iSup]
    exact ρ.σcontinuous (fun _ _ h => m h)

open Classical in
def pad (p : SigmaValuation (Set.Iic A)) : SigmaValuation L where
  toFun x := if h : x ≤ A then p ⟨x,h⟩ else ∞
  map_bot' := by rw [dite_eq_left bot_le]; exact p.map_bot
  monotone' x y l := by
    dsimp only
    by_cases m : y ≤ A
    · rw [dite_eq_left m,dite_eq_left (l.trans m)]
      exact p.mono l
    rw [dite_eq_right m]
    exact le_top
  modular' x y := by
    by_cases u : x ≤ A
    · by_cases v : y ≤ A
      · rw [dite_eq_left u,dite_eq_left v,dite_eq_left (sup_le u v),
          dite_eq_left (inf_le_left.trans u)]
        exact p.modular ⟨_,u⟩ ⟨_,v⟩
      rw [dite_eq_right v,dite_eq_right (show ¬ x ⊔ y ≤ A from fun t => v (le_sup_right.trans t))]
      simp
    rw [dite_eq_right u,dite_eq_right (show ¬ x ⊔ y ≤ A from fun t => u (le_sup_left.trans t))]
    simp
  σcontinuous' f m := by
    by_cases z : ∀ i, f i ≤ A
    · let g : ℕ → Set.Iic A := fun i => ⟨_,z i⟩
      have e : (⟨σSup f,σSup_le _ _ z⟩ : Set.Iic A) = σSup g :=
        Subtype.ext (Set.Iic.coe_iSup g).symm
      rw [dite_eq_left (σSup_le _ _ z),e,p.σcontinuous (show Monotone g from fun _ _ l => m l)]
      exact iSup_congr fun i => by rw [dite_eq_left (z i)]
    obtain ⟨i,h⟩ := not_forall.mp z
    rw [dite_eq_right (show ¬ σSup f ≤ A from fun l => h ((le_σSup _ i).trans l))]
    exact le_antisymm (le_iSup_of_le i (by rw [dite_eq_right h])) le_top

theorem pad_on (p : SigmaValuation (Set.Iic A)) (l : B ≤ A) :
    pad p B = p ⟨B,l⟩ := by
  classical
  exact dite_eq_left l

theorem pad_off (p : SigmaValuation (Set.Iic A)) (l : ¬ B ≤ A) : pad p B = ∞ := by
  classical
  exact dite_eq_right l

theorem pad_interval (p : SigmaValuation (Set.Iic A)) : (pad p).interval A = p :=
  SigmaValuation.ext fun x => pad_on p x.property

theorem interval_coco {ρ : SigmaValuation L} (h : ρ.IsCocontinuousOnFinite) (f : ρ A ≠ ∞) :
    (ρ.interval A).IsCocontinuous := by
  rintro S d ⟨a,m⟩
  have t : DirectedOn (· ≥ ·) (Subtype.val '' S) := by
    rintro _ ⟨i,u,rfl⟩ _ ⟨j,v,rfl⟩
    obtain ⟨k,w,l,r⟩ := d i u j v
    exact ⟨_,Set.mem_image_of_mem _ w,l,r⟩
  have b := Set.mem_image_of_mem Subtype.val m
  have l : sInf (Subtype.val '' S) ≤ A := (sInf_le b).trans a.property
  change ρ (sInf S).val = ⨅ x ∈ S, ρ x.val
  rw [Set.Iic.coe_sInf,inf_eq_right.mpr l,h _ t ⟨_,b⟩ ⟨_,b,(ρ.mono a.property).trans_lt
    (lt_top_iff_ne_top.mpr f)⟩,iInf_image]

theorem pad_coco {p : SigmaValuation (Set.Iic A)} (h : p.IsCocontinuous) :
    (pad p).IsCocontinuousOnFinite := by
  rintro S d _ ⟨a,m,f⟩
  have l : a ≤ A := Classical.byContradiction fun n => f.ne (pad_off _ n)
  let T : Set (Set.Iic A) := Subtype.val ⁻¹' S
  have t : DirectedOn (· ≥ ·) T := by
    intro i g j k
    obtain ⟨z,b,u,v⟩ := d _ g _ k
    exact ⟨⟨z,u.trans i.property⟩,b,u,v⟩
  have c (x) (b : x ∈ S) : ∃ y ∈ T, y.val ≤ x := by
    obtain ⟨y,k,u,v⟩ := d _ m _ b
    exact ⟨⟨_,u.trans l⟩,k,v⟩
  have e : (sInf T).val = sInf S := by
    refine le_antisymm (le_sInf ?_) ?_
    · intro x b
      obtain ⟨y,k,u⟩ := c x b
      exact (show (sInf T).val ≤ y.val from sInf_le k).trans u
    rw [Set.Iic.coe_sInf]
    exact le_inf ((sInf_le m).trans l) (sInf_le_sInf (Set.image_preimage_subset _ _))
  refine le_antisymm (le_iInf₂ fun _ k => (pad p).mono (sInf_le k)) ?_
  rw [← e,pad_on _ (sInf T).property,h T t ⟨⟨a,l⟩,m⟩]
  exact le_iInf₂ fun i k => iInf₂_le_of_le i.val k (pad_on p i.property).le

def IntervalProbability (A : L) :=
  ∃ p : SigmaValuation (Set.Iic A), p.IsProbabilityValuation

def IntervalContinuous (A : L) :=
  ∃ p : SigmaValuation (Set.Iic A), p.IsProbabilityValuation ∧ p.IsCocontinuous

theorem interval_probability_iff :
    IntervalProbability A ↔ ∃ ρ : SigmaValuation L, ρ A ≠ 0 ∧ ρ A ≠ ∞ := by
  constructor
  · rintro ⟨p,m⟩
    have a : pad p A = 1 := (pad_on p le_rfl).trans m.measure_top
    exact ⟨_,a.trans_ne one_ne_zero,a.trans_ne ENNReal.one_ne_top⟩
  rintro ⟨ρ,z,f⟩
  exact ⟨(ρ.times (ρ A)⁻¹).interval A,⟨ENNReal.inv_mul_cancel z f⟩⟩

theorem interval_continuous_iff :
    IntervalContinuous A ↔ ∃ ρ : SigmaValuation L,
      ρ.IsCocontinuousOnFinite ∧ ρ A ≠ 0 ∧ ρ A ≠ ∞ := by
  constructor
  · rintro ⟨p,m,h⟩
    have a : pad p A = 1 := (pad_on p le_rfl).trans m.measure_top
    exact ⟨_,pad_coco h,a.trans_ne one_ne_zero,a.trans_ne ENNReal.one_ne_top⟩
  rintro ⟨ρ,h,z,f⟩
  have e : ρ.times (ρ A)⁻¹ A = 1 := ENNReal.inv_mul_cancel z f
  exact ⟨_,⟨e⟩,interval_coco (h.times (ENNReal.inv_ne_top.mpr z))
    (e.trans_ne ENNReal.one_ne_top)⟩

theorem chargeable_iff_interval {X : Type*} [SigmaFrame X] {R : SigmaSublocale X} :
    Chargeable R ↔ IntervalContinuous R := interval_continuous_iff.symm

end SigmaValuation
end
