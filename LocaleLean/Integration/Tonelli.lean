/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.Product

/-! # Pointfree Tonelli for nonnegative lower functions

At height q the width is the section mass of the open {f > q}. Rational
horizontal sums of these widths live on X. A common refinement increases
the sum, so one increasing sequence computes their supremum. Integrating
it recovers the scalar horizontal sums for the product valuation.
-/

open SigmaCompleteLattice SigmaFrame SigmaFrame.Tensor
open scoped ENNReal LocaleIntegral
namespace LocaleLean.Integration
open LowerFunction
noncomputable section
universe u
variable {X Y : Type u} [SigmaFrame X] [SigmaFrame Y]

namespace Horizontal

private theorem ofRat_add {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (ofRat (a + b) : 𝓛₊ X) = ofRat a + ofRat b := by
  ext q
  rw [ofRat, ofRat, ofRat, add_step_above, step_above, step_above, step_above, top_inf_eq]
  split_ifs <;> simp <;> linarith

/-- A horizontal sum with lower functions as widths. -/
def functionStrips (w : ℚ → 𝓛₊ X) (a : ℚ) : List ℚ → 𝓛₊ X
  | [] => 0
  | b :: l => ofRat (b - a) * w b + functionStrips w b l

variable {w : ℚ → 𝓛₊ X}

private theorem insert_strip (hw : Antitone w) {a b : ℚ} {l : List ℚ}
    (hab : a ≤ b) (hl : ∀ x ∈ l, b ≤ x) :
    functionStrips w a l ≤ functionStrips w a (b :: l) := by
  cases l with
  | nil => exact bot_le
  | cons c l =>
    have hbc := hl c (by simp)
    have e : c - a = (b - a) + (c - b) := by ring
    simp only [functionStrips]
    rw [e, ofRat_add (sub_nonneg.mpr hab) (sub_nonneg.mpr hbc), add_mul, add_assoc]
    exact LowerFunction.add_mono (LowerFunction.mul_mono le_rfl (hw hbc)) le_rfl

theorem functionStrips_refine (hw : Antitone w) {l m : List ℚ} (h : l.Sublist m)
    {a : ℚ} (hm : (a :: m).Pairwise (· ≤ ·)) :
    functionStrips w a l ≤ functionStrips w a m := by
  induction h generalizing a with
  | slnil => exact le_rfl
  | @cons l m b h ih =>
    obtain ⟨ha, hb⟩ := List.pairwise_cons.mp hm
    exact (insert_strip hw (ha b (by simp))
      (fun x hx => (List.pairwise_cons.mp hb).1 x (h.subset hx))).trans
      (LowerFunction.add_mono le_rfl (ih hb))
  | cons_cons b _ ih => exact LowerFunction.add_mono le_rfl (ih (List.pairwise_cons.mp hm).2)

theorem layerIntegral_functionStrips (μ : SigmaValuation X) (w : ℚ → 𝓛₊ X)
    (a : ℚ) (l : List ℚ) :
    (∫ₗ functionStrips w a l ∂μ) = strips (fun q => ∫ₗ w q ∂μ) a l := by
  induction l generalizing a with
  | nil => exact layerIntegral_zero μ
  | cons b l ih =>
    rw [functionStrips, strips, layerIntegral_add, layerIntegral_ofRat_mul, ih, Rat.cast_sub]

private theorem cofinal :
    ∃ L : ℕ → Levels, (∀ i j, i ≤ j → (L i).val.Sublist (L j).val) ∧
      ∀ l : Levels, ∃ i, l.val.Sublist (L i).val := by
  let : Nonempty Levels := ⟨⟨[], by simp⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat Levels
  choose refineBoth left right using common
  let L (n : ℕ) : Levels :=
    Nat.rec (motive := fun _ => Levels) (e 0) (fun i l => refineBoth l (e i)) n
  refine ⟨L, ?_, ?_⟩
  · intro i j h
    induction h with
    | refl => exact List.Sublist.refl _
    | @step j _ ih => exact ih.trans (left (L j) (e j))
  · intro l
    obtain ⟨i, rfl⟩ := he l
    exact ⟨i + 1, right (L i) (e i)⟩

/-- Area computed internally in lower functions. -/
def functionArea (w : ℚ → 𝓛₊ X) : 𝓛₊ X :=
  supSeq fun n => functionStrips w 0 (cofinal.choose n).val

theorem functionArea_le {g : 𝓛₊ X}
    (h : ∀ l : Levels, functionStrips w 0 l.val ≤ g) : functionArea w ≤ g :=
  supSeq_le fun n => h (cofinal.choose n)

theorem le_functionArea (hw : Antitone w) (l : Levels) :
    functionStrips w 0 l.val ≤ functionArea w := by
  obtain ⟨n, hn⟩ := cofinal.choose_spec.2 l
  exact (functionStrips_refine hw hn (cofinal.choose n).property).trans
    (le_supSeq (fun i => functionStrips w 0 (cofinal.choose i).val) n)

theorem layerIntegral_functionArea (μ : SigmaValuation X) (hw : Antitone w) :
    (∫ₗ functionArea w ∂μ) = area fun q => ∫ₗ w q ∂μ := by
  apply le_antisymm
  · have hm : Monotone fun i => functionStrips w 0 (cofinal.choose i).val :=
      fun i j h =>
        functionStrips_refine hw (cofinal.choose_spec.1 i j h) (cofinal.choose j).property
    rw [functionArea, layerIntegral_supSeq μ hm]
    apply iSup_le
    intro n
    rw [layerIntegral_functionStrips]
    exact le_iSup (fun l : Levels => strips (fun q => ∫ₗ w q ∂μ) 0 l.val) (cofinal.choose n)
  · apply iSup_le
    intro l
    rw [← layerIntegral_functionStrips]
    exact layerIntegral_mono μ (le_functionArea hw l)

theorem functionStrips_mono {v : ℚ → 𝓛₊ X} (h : w ≤ v) (a : ℚ) (l : List ℚ) :
    functionStrips w a l ≤ functionStrips v a l := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons b l ih => exact LowerFunction.add_mono (LowerFunction.mul_mono le_rfl (h b)) (ih b)

theorem functionArea_mono : Monotone (functionArea (X := X)) :=
  fun _ _ h => supSeq_le fun n => (functionStrips_mono h _ _).trans
    (le_supSeq (fun i => functionStrips _ 0 (cofinal.choose i).val) n)

private theorem functionStrips_limit {v : ℕ → ℚ → 𝓛₊ X} (hv : Monotone v) (a : ℚ) (l : List ℚ) :
    functionStrips (fun q => supSeq fun n => v n q) a l =
      supSeq fun n => functionStrips (v n) a l := by
  induction l generalizing a with
  | nil =>
    exact le_antisymm (le_supSeq (fun _ => (0 : 𝓛₊ X)) 0) (supSeq_le fun _ => le_rfl)
  | cons b l ih =>
    have hm : Monotone fun i => ofRat (b - a) * v i b :=
      fun _ _ h => LowerFunction.mul_mono le_rfl (hv h b)
    have hn : Monotone fun i => functionStrips (v i) b l :=
      fun _ _ h => functionStrips_mono (hv h) _ _
    rw [functionStrips, mul_supSeq, ih, supSeq_add_supSeq hm hn]
    rfl

theorem functionArea_limit {v : ℕ → ℚ → 𝓛₊ X} (hv : Monotone v) (ha : ∀ i, Antitone (v i)) :
    functionArea (fun q => supSeq fun n => v n q) = supSeq fun n => functionArea (v n) := by
  apply le_antisymm
  · apply functionArea_le
    intro l
    rw [functionStrips_limit hv]
    exact supSeq_le fun i => (le_functionArea (ha i) l).trans
      (le_supSeq (fun n => functionArea (v n)) i)
  · exact supSeq_le fun n => functionArea_mono fun q => le_supSeq (fun i => v i q) n

private theorem strip_bound {g : 𝓛₊ X} {c : ℚ}
    (hw : ∀ q, 0 ≤ q → w q = if q < c then g else 0)
    {a : ℚ} (ha : 0 ≤ a) {l : List ℚ} (hl : (a :: l).Pairwise (· ≤ ·)) :
    functionStrips w a l ≤ ofRat (c - a) * g := by
  induction l generalizing a with
  | nil => exact bot_le
  | cons b l ih =>
    obtain ⟨h, ht⟩ := List.pairwise_cons.mp hl
    have hab := h b (by simp)
    have hb := ha.trans hab
    rw [functionStrips, hw b hb]
    refine (LowerFunction.add_mono le_rfl (ih hb ht)).trans ?_
    split
    next e =>
      rw [← add_mul, ← ofRat_add (sub_nonneg.mpr hab) (sub_nonneg.mpr e.le),
        add_comm (b - a), sub_add_sub_cancel]
    · rw [mul_zero, zero_add]
      apply LowerFunction.mul_mono _ le_rfl
      intro q
      rw [ofRat, ofRat, step_above, step_above]
      split_ifs <;> first | exact le_rfl | exact bot_le | linarith

theorem functionArea_step {g : 𝓛₊ X} {c : ℚ} (ha : Antitone w)
    (hw : ∀ q, 0 ≤ q → w q = if q < c then g else 0) : functionArea w = ofRat c * g := by
  apply le_antisymm
  · exact functionArea_le fun l => by simpa using strip_bound hw le_rfl l.property
  intro q
  by_cases hq : q < 0
  · rw [(functionArea w).negative _ hq]; exact le_top
  apply mul_above_le (le_of_not_gt hq)
  intro a b h₁ h₂ h
  rw [ofRat, step_above, ite_eq_right (not_lt.mpr h₁.le)]
  split
  next hac =>
    obtain ⟨r, har, hrc⟩ := exists_between hac
    have hr := (h₁.trans har).le
    have k := le_functionArea ha ⟨[r], by simp [hr]⟩
    simp only [functionStrips, sub_zero, hw r hr, ite_eq_left hrc, add_zero] at k
    refine le_trans ?_ (k q)
    have e := le_mul_above (ofRat r) g h₁ h₂ h
    rwa [ofRat, step_above, ite_eq_right (not_lt.mpr h₁.le), ite_eq_left har] at e
  · rw [bot_inf_eq]; exact bot_le

end Horizontal

variable [DecidableEq X] [DecidableEq Y] (μ : SigmaValuation X) (ν : SigmaValuation Y)

/-- Integrate out Y, retaining a lower function on X. -/
def innerIntegral (f : 𝓛₊ (X ⊗σ Y)) : 𝓛₊ X :=
  Horizontal.functionArea fun q => sectionMass ν (f.above q)

theorem innerIntegral_mono : Monotone (innerIntegral (X := X) ν) :=
  fun _ _ h => Horizontal.functionArea_mono fun q => sectionMass_mono ν (h q)

theorem innerIntegral_supSeq {f : ℕ → 𝓛₊ (X ⊗σ Y)} (hf : Monotone f) :
    innerIntegral ν (supSeq f) = supSeq fun n => innerIntegral ν (f n) := by
  have e (q : ℚ) : sectionMass ν ((supSeq f).above q) =
      supSeq fun n => sectionMass ν ((f n).above q) :=
    sectionMass_σSup ν (W := fun n => (f n).above q) fun _ _ h => hf h q
  simp only [innerIntegral, e]
  exact Horizontal.functionArea_limit (v := fun n q => sectionMass ν ((f n).above q))
    (fun _ _ h q => sectionMass_mono ν (hf h q))
    (fun n _ _ h => sectionMass_mono ν ((f n).antitone h))

theorem innerIntegral_step (c : ℚ) (W : X ⊗σ Y) :
    innerIntegral ν (step c W) = ofRat c * sectionMass ν W := by
  apply Horizontal.functionArea_step (w := fun q => sectionMass ν ((step c W).above q))
    (fun _ _ h => sectionMass_mono ν ((step c W).antitone h))
  intro q hq
  rw [step_above, ite_eq_right (not_lt.mpr hq)]
  split
  · rfl
  · exact sectionMass_bot ν

@[simp] theorem innerIntegral_indicator (W : X ⊗σ Y) :
    innerIntegral ν (𝟙ₒ W) = sectionMass ν W := by
  rw [indicator, innerIntegral_step]
  exact one_mul _

/-- Tonelli, in product-integral form. -/
theorem layerIntegral_innerIntegral (f : 𝓛₊ (X ⊗σ Y)) :
    (∫ₗ innerIntegral ν f ∂μ) = ∫ₗ f ∂(μ ⊗ᵥ ν) :=
  Horizontal.layerIntegral_functionArea μ
    (w := fun q => sectionMass ν (f.above q)) fun _ _ h => sectionMass_mono ν (f.antitone h)

/-- Tonelli, in order-exchange form. No points or σ-finiteness are required. -/
theorem tonelli (f : 𝓛₊ (X ⊗σ Y)) :
    (∫ₗ innerIntegral ν f ∂μ) = ∫ₗ innerIntegral μ (f.pullback swap) ∂ν := by
  rw [layerIntegral_innerIntegral, layerIntegral_innerIntegral]
  exact (layerIntegral_pullback (μ ⊗ᵥ ν) (ν ⊗ᵥ μ) swap (μ.prod_swap ν) f).symm

end
end LocaleLean.Integration
