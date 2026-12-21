/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.AnonymousParts
import LocaleLean.Integration.SingularCarriers
import LocaleLean.Integration.AdditiveEvaluation

/-! # Pricing from one known finite reference and addition

A finite certificate adds reciprocal-integer shares of parts of the
reference. For any finite target the supremum over its certified
summands is exactly the price of its absolutely continuous part.
A separate absorption test handles regions outside all finite patches.
-/

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice NullMixtures
noncomputable section

open SigmaSublocale (openSub)

namespace NullMixtures
variable {D X : Type*} [SigmaFrame X]
  (a : D → D → D) (Z : X → Set D) (ref : D) (rates : SigmaSublocale X → ℝ≥0∞) (x : X)

/-- The inputs are the table, the recovered zero tests and one named
law with its Boolean prices. -/
inductive Quoted : D → ℝ≥0∞ → Prop where
  | piece (p : D) (n : ℕ) (A : SigmaSublocale X)
      (h : partOf a Z ref A (repeatAdd a p n p)) :
      Quoted p (rates (A ⊓ openSub x) / (↑(n+1) : ℝ≥0∞))
  | sum {p q t u} (l : Quoted p t) (r : Quoted q u) : Quoted (a p q) (t+u)

def lowerQuote (p : D) :=
  ⨆ t ∈ {t | ∃ q, summand a q p ∧ Quoted a Z ref rates x q t}, t

def exposed (p : D) := ∃ b, a p b = p ∧ b ∉ Z x

open Classical in
def readPrice (p : D) : ℝ≥0∞ :=
  if exposed a Z x p then ∞ else lowerQuote a Z ref rates x p

end NullMixtures

namespace SigmaValuation
variable {X : Type*} [SigmaFrame X] {p q r : SigmaValuation X} {x : X}

theorem summand_trans (h : summand plus p q) (k : summand plus q r) :
    summand plus p r := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := k
  exact ⟨a.plus b,SigmaValuation.ext fun _ => (add_assoc _ _ _).symm⟩

theorem exposed_iff : exposed plus atZero x p ↔ openSub x ∉ p.covered := by
  constructor
  · rintro ⟨b,h,t⟩ k
    obtain ⟨u,m,f,l⟩ := covered_seq k
    have z := (b.zero_σSup u).mpr fun i => absorbs_iff.mp h _ (f i)
    exact t (b.zeroIdeal.down_closed' (SigmaSublocale.openSub_le_openSub_iff.mp l) z)
  intro n
  let b := ofZeros p.covered_lower p.covered_closed
  exact ⟨b.onOpens,absorbs_iff.mpr fun _ e =>
    ofZeros_in p.covered_lower p.covered_closed (covered_finite e),
    mt (ofZeros_iff p.covered_lower p.covered_closed).mp n⟩

theorem repeated (p : SigmaValuation X) (n : ℕ) (x) :
    repeatAdd plus p n p x = (↑(n+1) : ℝ≥0∞) * p x := by
  rw [repeatAdd_apply,Nat.cast_succ,add_mul,one_mul]

namespace FiniteLaw
variable {μ ν ρ τ : FiniteLaw X} {t : ℝ≥0∞}

theorem share_iff {n : ℕ} {A : SigmaSublocale X} :
    partOf plus atZero μ.val A (repeatAdd plus p n p) ↔
      p = ((μ.fraction n).part A).val := by
  rw [part_iff,fraction,part_scale _ _ (by simp),SigmaValuation.ext_iff,
    SigmaValuation.ext_iff]
  apply forall_congr'
  intro y
  rw [repeated,scale_apply]
  constructor
  · intro e
    rw [← e,← mul_assoc,ENNReal.inv_mul_cancel (by simp) (by simp),one_mul]
  intro e
  rw [e,← mul_assoc,ENNReal.mul_inv_cancel (by simp) (by simp),one_mul]

theorem sound_quote (h : Quoted plus atZero μ.val μ.price x p t) :
    ∃ v : FiniteLaw X, p = v.val ∧ v.AC μ ∧ t = v x := by
  induction h with
  | piece q n A k =>
    exact ⟨_,share_iff.mp k,AC.of_le (IsPiece.le ⟨n,A,rfl⟩),
      ((piece_price μ n A (openSub x)).symm.trans (price_open _ _))⟩
  | sum _ _ l r =>
    obtain ⟨a,rfl,s,rfl⟩ := l
    obtain ⟨b,rfl,t,rfl⟩ := r
    exact ⟨a+b,rfl,fun A z => by rw [price_add,s A z,t A z,add_zero],rfl⟩

theorem IsPiece.quoted (h : μ.IsPiece ν) (x : X) :
    Quoted plus atZero μ.val μ.price x ν.val (ν x) := by
  obtain ⟨n,A,rfl⟩ := h
  rw [← price_open _ x,piece_price]
  exact .piece _ n A (share_iff.mpr rfl)

theorem quoted_prefix {f : ℕ → FiniteLaw X} (m : ∀ n, μ.IsPiece (f n)) (x : X) (n) :
    Quoted plus atZero μ.val μ.price x (prefixLaw f n).val (prefixLaw f n x) := by
  induction n with
  | zero =>
    rw [prefixLaw,Finset.sum_range_zero]
    exact μ.piece_zero.quoted x
  | succ n h =>
    rw [prefixLaw,Finset.sum_range_succ]
    exact .sum h ((m n).quoted x)

theorem AC.le_lowerQuote (h : ν.AC μ) (k : summand plus ν.val p) (x : X) :
    ν x ≤ lowerQuote plus atZero μ.val μ.price x p := by
  obtain ⟨f,m,e⟩ := h.series
  have s := IsSeries.of_prices e
  rw [s.eval]
  exact iSup_le fun n => le_iSup₂_of_le (prefixLaw f n x)
    ⟨_,summand_trans (summand_iff.mpr (s.prefix_le n)) k,quoted_prefix m x n⟩ le_rfl

theorem Decomposition.calibration (h : Decomposition μ ν ρ τ) (x : X) :
    lowerQuote plus atZero μ.val μ.price x ν.val = ρ x := by
  refine le_antisymm (iSup₂_le ?_) (h.ac.le_lowerQuote
    (summand_iff.mpr h.greatest_ac.1.1) x)
  rintro t ⟨p,s,k⟩
  obtain ⟨w,rfl,b,rfl⟩ := sound_quote k
  exact eval_le (h.greatest_ac.2 ⟨summand_iff.mp s,b⟩) x

/-- Every finite law is absolutely continuous for the Boolean price. -/
def Controls (μ : FiniteLaw X) := ∀ ν : FiniteLaw X, ν.AC μ

theorem controls_iff (μ : FiniteLaw X) :
    μ.Controls ↔ ∀ A, μ.price A = 0 ↔ ¬ CarriesProbability A := by
  simp only [carries_iff_price,not_exists,not_not]
  exact ⟨fun h A => ⟨fun z ν => h ν A z,fun k => k μ⟩,fun h ν A z => (h A).mp z ν⟩

theorem Controls.of_universal (faith : Random.IsFaithful μ.val) (u : UniversalExtension X) :
    μ.Controls := by
  intro ν A z
  have r := zero_rare (μ := μ) (A := A) z
  rw [μ.carrier_top.mpr faith] at r
  exact Classical.byContradiction fun n => (UniversalExtension.iff_no_rare μ faith).mp u A r
    (carries_iff_price.mpr ⟨ν,n⟩)

theorem Controls.of_fitted (faith : Random.IsFaithful μ.val) (fit : SigmaSublocale.IsFitted X) :
    μ.Controls := .of_universal faith (UniversalExtension.fitted fit)

theorem lowerQuote_le (μ : FiniteLaw X) (p : SigmaValuation X) (x : X) :
    lowerQuote plus atZero μ.val μ.price x p ≤ p x := by
  apply iSup₂_le
  rintro t ⟨q,h,k⟩
  obtain ⟨v,rfl,_,rfl⟩ := sound_quote k
  exact le_of_summand h x

theorem Controls.read (h : μ.Controls) (p : SigmaValuation X) (x : X) :
    readPrice plus atZero μ.val μ.price x p = p x := by
  unfold readPrice
  split
  next e => exact (not_ne_iff.mp (mt covered_finite (exposed_iff.mp e))).symm
  next e =>
    have c := not_not.mp (mt exposed_iff.mpr e)
    refine le_antisymm (lowerQuote_le _ _ _) ?_
    conv_lhs => rw [covered_observable c]
    apply iSup_le
    intro u
    have t : summand plus (p.patchLawAt u).val p :=
      ⟨p.increment u.val u.property (sup_inf_left u.val),SigmaValuation.ext fun y =>
        (add_comm _ _).trans (p.increment_add _ _ _ y)⟩
    exact (h _).le_lowerQuote t x

theorem readPrice_iff (μ : FiniteLaw X) :
    (∀ p x, readPrice plus atZero μ.val μ.price x p = p x) ↔ μ.Controls := by
  refine ⟨fun h ν => ?_,fun k => k.read⟩
  obtain ⟨ρ,τ,d,_⟩ := decompose μ ν
  have e : ρ = ν := by
    apply ext
    intro x
    have n : ¬ exposed plus atZero x ν.val := fun m =>
      exposed_iff.mp m (covered_finite (ν.ne_top _))
    have b := h ν.val x
    rw [readPrice,ite_eq_right n,d.calibration] at b
    exact b
  exact e ▸ d.ac

end FiniteLaw
end SigmaValuation
end
