/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RegularLogic
import LocaleLean.Integration.CoinQuotients
import LocaleLean.Integration.ClopenCuts
import LocaleLean.Integration.BooleanPrice

/-! # Matching the laws on several disjoint closed parts

The basic costs and interpolation tools for matching clopen tests
while carrying a prescribed dense null intersection to another.
-/

open scoped ENNReal
open SigmaSublocale SigmaValuation SigmaValuation.FiniteLaw SigmaCompleteLattice
open LocaleLean.Integration LocaleLean.Integration.ClopenCuts
noncomputable section
namespace LocaleLean.Integration.NullMatching
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y] {μ : FiniteLaw X} {ν : FiniteLaw Y}
  {A B F G T : SigmaSublocale X} {a b c d : Clopen X}
local notation "L" => SigmaSublocale X

structure Splittable (μ : FiniteLaw X) : Prop where
  faith : Random.IsFaithful μ.val
  gen : ClopenGenerated X
  atoms : ∀ A : SigmaSublocale X, ¬ IsAtom A

theorem Splittable.fit (s : Splittable μ) : IsFitted X :=
  Conditioning.fitted_of_clopens s.gen

theorem Splittable.ordinary (s : Splittable μ) (A : L) : μ.price A = μ.val.outerSub A :=
  (μ.ordinary_iff.mpr (μ.val.approximate_of_fitted s.fit) A).symm

def Closed (A : L) := ∃ u, A = closedSub u

theorem Closed.bot : Closed (⊥ : L) := ⟨⊤,((closed_eq_bot_iff _).mpr rfl).symm⟩

theorem Closed.inf (h : Closed A) (k : Closed B) : Closed (A ⊓ B) := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,rfl⟩ := k
  exact ⟨_,(closedSub_sup u v).symm⟩

theorem Closed.sup (h : Closed A) (k : Closed B) : Closed (A ⊔ B) := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,rfl⟩ := k
  exact ⟨_,(closedSub_inf u v).symm⟩

theorem Closed.comp (h : Closed A) : IsComplemented A := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨_,closedSub_isCompl_openSub u⟩

def mask (a : Clopen X) : L := openSub a.elt

@[simp] theorem mask_bot : mask (⊥ : Clopen X) = ⊥ := openSub_bot
@[simp] theorem mask_top : mask (⊤ : Clopen X) = ⊤ := openSub_top

theorem mask_inf (a b : Clopen X) : mask (a ⊓ b) = mask a ⊓ mask b := openSub_inf _ _
theorem mask_sup (a b : Clopen X) : mask (a ⊔ b) = mask a ⊔ mask b := openSub_sup _ _
theorem mask_mono (h : a ≤ b) : mask a ≤ mask b := openSub_mono h

theorem mask_comp (a : Clopen X) : IsCompl (mask a) (mask aᶜ) :=
  IsCompl.of_eq (by rw [← mask_inf,inf_compl_eq_bot,mask_bot])
    (by rw [← mask_sup,sup_compl_eq_top,mask_top])

theorem mask_closed (a : Clopen X) : Closed (mask a) :=
  ⟨a.compl,(mask_comp a).left_unique (closedSub_isCompl_openSub a.compl)⟩

theorem Closed.between (h : Closed A) (s : Splittable μ) {v : X} (l : A ≤ openSub v) :
    ∃ c : Clopen X, A ≤ mask c ∧ c.elt ≤ v := by
  let := s.gen.regular
  obtain ⟨u,rfl⟩ := h
  obtain ⟨x,y,d,e,f⟩ := IsRegularσFrame.normal (closedSub_le_openSub_iff.mp l)
  obtain ⟨c,p,q⟩ := s.faith.clopen_between (a := x) (b := v) ⟨y,d,f⟩
  exact ⟨c,(closedSub_le_openSub_iff.mpr ((sup_comm _ _).trans e)).trans (openSub_mono p),q⟩

theorem Closed.separate (h : Closed A) (k : Closed B) (s : Splittable μ) (p : Disjoint A B) :
    ∃ c : Clopen X, A ≤ mask c ∧ B ≤ mask cᶜ := by
  obtain ⟨u,rfl⟩ := k
  obtain ⟨c,l,r⟩ := h.between s ((openSub_isCompl_closedSub _).le_left_iff.mpr p)
  exact ⟨c,l,(mask_comp c).le_right_iff.mpr
    ((closedSub_isCompl_openSub u).disjoint.mono_right (openSub_mono r))⟩

def amount (μ : FiniteLaw X) (A : L) : ℝ := (μ.price A).toReal

theorem amount_mask (μ : FiniteLaw X) (a : Clopen X) :
    amount μ (mask a) = cost μ.val a := by rw [amount,mask,price_open]; rfl

theorem amount_cut (μ : FiniteLaw X) (A : L) (a : Clopen X) :
    amount μ (A ⊓ mask a) = cost (μ.part A).val a := by
  rw [amount,mask,price_cut]
  rfl

@[simp] theorem amount_bot (μ : FiniteLaw X) : amount μ ⊥ = 0 := by simp [amount]

theorem amount_nonneg (μ : FiniteLaw X) (A : L) : 0 ≤ amount μ A := ENNReal.toReal_nonneg

theorem amount_mono (μ : FiniteLaw X) : Monotone (amount μ) :=
  fun _ _ h => ENNReal.toReal_mono (μ.price_ne_top _) (μ.price_mono h)

theorem amount_sum (μ : FiniteLaw X) (p : Disjoint A B) :
    amount μ (A ⊔ B) = amount μ A + amount μ B := by
  have v := μ.price_modular A B
  rw [p.eq_bot,price_bot,add_zero] at v
  rw [amount,amount,amount,← v,ENNReal.toReal_add (μ.price_ne_top _) (μ.price_ne_top _)]

end LocaleLean.Integration.NullMatching
end
