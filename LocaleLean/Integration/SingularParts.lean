/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ExhaustSublaws

/-! # Absolute continuity and singularity for the Boolean price

Even without a σ-valuation on the region lattice, inclusion of null
families is the usual band relation on the cone of finite laws.
Singularity is concentration up to arbitrarily small loss on a region
of zero Boolean price for the other law.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
variable {X : Type*} [SigmaFrame X]
  {μ ν ρ τ : FiniteLaw X} {A B : SigmaSublocale X}

/-- Nullity here always refers to Boolean prices on all regions. -/
def AC (ν μ : FiniteLaw X) := ∀ A, μ.price A = 0 → ν.price A = 0

/-- The two laws have no common nonzero sublaw. -/
def Singular (ν μ : FiniteLaw X) := ∀ ρ, ρ ≤ ν → ρ ≤ μ → ρ = 0

theorem AC.of_le (h : ρ ≤ ν) : ρ.AC ν :=
  fun A z => bot_unique ((le_iff_prices.mp h A).trans_eq z)

theorem AC.trans (h : ρ.AC ν) (k : ν.AC μ) : ρ.AC μ := fun A z => h A (k A z)

theorem Singular.symm (h : ν.Singular μ) : μ.Singular ν := fun _ k l => h _ l k

theorem Singular.down (h : ν.Singular μ) (l : ρ ≤ ν) : ρ.Singular μ :=
  fun _ k => h _ (k.trans l)

def fraction (μ : FiniteLaw X) (n : ℕ) : FiniteLaw X :=
  μ.scale ((↑(n+1) : ℝ≥0∞)⁻¹) (by simp)

theorem fraction_le (μ : FiniteLaw X) (n : ℕ) : μ.fraction n ≤ μ := by
  apply le_iff_prices.mpr
  intro A
  rw [fraction,price_scale _ _ (by simp)]
  exact (mul_le_mul_left (ENNReal.inv_le_one.mpr (by norm_cast; omega)) _).trans_eq (one_mul _)

/-- A reciprocal integer times a restriction of the reference law. -/
def IsPiece (μ ρ : FiniteLaw X) := ∃ n A, ρ = (μ.fraction n).part A

theorem piece_zero (μ : FiniteLaw X) : μ.IsPiece 0 := ⟨0,⊥,by simp⟩

theorem IsPiece.le (h : μ.IsPiece ρ) : ρ ≤ μ := by
  obtain ⟨n,A,rfl⟩ := h
  exact (part_le _ _).trans (fraction_le _ _)

theorem piece_price (μ : FiniteLaw X) (n : ℕ) (A B : SigmaSublocale X) :
    ((μ.fraction n).part A).price B = μ.price (A ⊓ B) / (↑(n+1) : ℝ≥0∞) := by
  rw [price_part,fraction,price_scale _ _ (by simp),ENNReal.div_eq_inv_mul]

/-- A reference piece on almost all the target mass. It can have zero
price if the target is singular. -/
theorem large_piece (μ : FiniteLaw X) {r : ℝ≥0∞} (l : r < ν ⊤) :
    ∃ n A, (μ.fraction n).part A ≤ ν ∧ r < ν.price A := by
  obtain ⟨n,k⟩ := ENNReal.exists_nat_mul_gt (tsub_pos_of_lt l).ne' (μ.ne_top ⊤)
  cases n with
  | zero => simp at k
  | succ n =>
    let t := μ.fraction n
    have d : t ⊤ < ν ⊤ - r := by
      change (↑(n+1) : ℝ≥0∞)⁻¹ * μ ⊤ < _
      rw [← ENNReal.div_eq_inv_mul,ENNReal.div_lt_iff (Or.inl (by simp)) (Or.inl (by simp)),
        mul_comm]
      exact k
    have e : t.price ⊤ + r < ν.price ⊤ := by
      rw [price_top,price_top,add_comm]
      exact lt_tsub_iff_left.mp d
    obtain ⟨A,_,h,b⟩ := positive_region (le_self_add.trans_lt e)
    exact ⟨n,A,h.trans (ν.part_le _),
      ((lt_tsub_iff_left.mpr e).trans_le le_add_self).trans_le b⟩

theorem piece_zero_iff (μ : FiniteLaw X) (n : ℕ) (A : SigmaSublocale X) :
    (μ.fraction n).part A = 0 ↔ μ.price A = 0 := by
  have e : ((μ.fraction n).part A).price ⊤ = 0 ↔ μ.price A = 0 := by
    rw [piece_price,inf_top_eq,ENNReal.div_eq_inv_mul,mul_eq_zero]
    simp
  rw [price_top] at e
  exact ⟨fun k => e.mp (by rw [k,zero_apply]),fun k => eq_zero_of_top (e.mpr k)⟩

theorem approximate_null (h : ∀ u, μ.IsPiece u → u ≤ ν → u = 0)
    {r : ℝ≥0∞} (l : r < ν ⊤) :
    ∃ A, μ.price A = 0 ∧ r < ν.price A := by
  obtain ⟨n,A,s,g⟩ := large_piece μ l
  exact ⟨A,(piece_zero_iff _ _ _).mp (h _ ⟨n,A,rfl⟩ s),g⟩

theorem Singular.approx (h : ν.Singular μ) {r : ℝ≥0∞} (l : r < ν ⊤) :
    ∃ A, μ.price A = 0 ∧ r < ν.price A :=
  approximate_null (fun u m s => h u s m.le) l

theorem AC.eq_zero (h : ν.AC μ) (s : ν.Singular μ) : ν = 0 := by
  apply eq_zero_of_top
  by_contra k
  obtain ⟨A,z,l⟩ := s.approx (pos_iff_ne_zero.mpr k)
  exact l.ne' (h A z)

theorem singular_of_no_piece (h : ∀ u, μ.IsPiece u → u ≤ ν → u = 0) :
    ν.Singular μ := by
  intro w l m
  apply eq_zero_of_top
  by_contra k
  obtain ⟨A,z,b⟩ := approximate_null
    (fun u g s => h u g (s.trans l)) (pos_iff_ne_zero.mpr k)
  exact b.ne' (AC.of_le m A z)

theorem singular_iff :
    ν.Singular μ ↔ ∀ r < ν ⊤, ∃ A, μ.price A = 0 ∧ r < ν.price A := by
  refine ⟨fun h _ => h.approx,fun h w k s => ?_⟩
  obtain ⟨r,rfl⟩ := le_iff_exists.mp k
  apply eq_zero_of_top
  by_contra l
  have t : r ⊤ < (w + r) ⊤ := by
    rw [add_apply,add_comm]
    exact ENNReal.lt_add_right (r.ne_top _) l
  obtain ⟨A,z,p⟩ := h _ t
  rw [price_add,AC.of_le s A z,zero_add] at p
  exact p.not_ge (r.price_bound _)

/-- Absolute continuity is an order property of the cone. -/
theorem ac_iff_band : ν.AC μ ↔ ∀ w ≤ ν, w.Singular μ → w = 0 := by
  refine ⟨fun _h w k => ((AC.of_le k).trans _h).eq_zero,fun h A z => ?_⟩
  have k : (ν.part A).Singular μ := fun _ s m =>
    price_zero_iff.mp z _ m ((carrier_mono s).trans (ν.part_carrier A))
  rw [price,h _ (ν.part_le _) k,zero_apply]

theorem Singular.sup_null (h : τ.Singular μ) :
    (⨆ A : {A // μ.price A = 0}, τ.price A.val) = τ ⊤ := by
  apply le_antisymm (iSup_le fun _ => τ.price_bound _)
  by_contra! k
  obtain ⟨A,z,l⟩ := h.approx k
  exact l.not_ge (le_iSup (fun A : {A // μ.price A = 0} => τ.price A.val) ⟨A,z⟩)

/-- A singular summand never helps dominate an absolutely continuous law. -/
theorem AC.remove (k : ρ.AC μ) (s : τ.Singular μ) (l : ρ ≤ ν + τ) : ρ ≤ ν := by
  apply le_iff_prices.mpr
  intro B
  apply (ENNReal.add_le_add_iff_right (τ.ne_top ⊤)).mp
  have : Nonempty {A // μ.price A = 0} := ⟨⟨⊥,μ.price_bot⟩⟩
  conv_lhs => rw [← s.sup_null,ENNReal.add_iSup]
  apply iSup_le
  rintro ⟨A,z⟩
  have e (w : FiniteLaw X) (t : w.price A = 0) : w.price (A ⊔ B) = w.price B := by
    apply le_antisymm _ (w.price_mono le_sup_right)
    exact le_self_add.trans_eq ((w.price_modular A B).symm.trans (by rw [t,zero_add]))
  obtain ⟨u,f⟩ := le_iff_exists.mp l
  have r := u.price_mono (le_sup_left : A ≤ A ⊔ B)
  have t (W) := congrArg (fun g : FiniteLaw X => g.price W) f
  simp only [price_add] at t
  have a := t A
  rw [k A z,zero_add] at a
  have b := t (A ⊔ B)
  rw [e _ (k A z)] at b
  have w := ν.price_modular A B
  apply (ENNReal.add_le_add_iff_left (ν.price_ne_top A)).mp
  rw [add_left_comm,← add_assoc _ (ν.price B),w]
  rw [← a]
  exact ((add_le_add_right r _).trans_eq b).trans
    (add_le_add le_self_add (τ.price_bound _))

end SigmaValuation.FiniteLaw
end
