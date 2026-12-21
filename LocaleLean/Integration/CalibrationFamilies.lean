/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.LawBands

/-! # Recovering prices from a family of references

A set of priced finite laws suffices if no nonzero finite law is
singular to every member. Each law then has a series of pieces of
references. These finite certificates recover prices on all tests.
-/

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice NullMixtures
noncomputable section

open SigmaSublocale (openSub)

namespace NullMixtures
variable {D X : Type*} [SigmaFrame X] (a : D → D → D) (Z : X → Set D)
  (H : Set (D × (SigmaSublocale X → ℝ≥0∞))) (x : X)

/-- Finite lower bounds assembled from different calibrated laws. -/
inductive Certificate : D → ℝ≥0∞ → Prop where
  | zero (p : D) : Certificate p 0
  | quote {p t ref rates} (h : (ref,rates) ∈ H) (k : Quoted a Z ref rates x p t) :
      Certificate p t
  | sum {p q t u} (l : Certificate p t) (r : Certificate q u) : Certificate (a p q) (t+u)

def certified (p : D) :=
  ⨆ t ∈ {t | ∃ q, summand a q p ∧ Certificate a Z H x q t}, t

open Classical in
def recoverPrice (p : D) : ℝ≥0∞ :=
  if exposed a Z x p then ∞ else certified a Z H x p

end NullMixtures

namespace SigmaValuation.FiniteLaw
variable {X : Type*} [SigmaFrame X] {H : Set (FiniteLaw X)}
  {μ ν : FiniteLaw X} {p q : SigmaValuation X} {x : X} {t : ℝ≥0∞}

/-- A family with trivial common singular complement. -/
def Total (H : Set (FiniteLaw X)) :=
  ∀ ν : FiniteLaw X, (∀ μ ∈ H, ν.Singular μ) → ν = 0

theorem total_singleton : Total {μ} ↔ μ.Controls := by
  constructor
  · intro h ν
    exact ac_iff_band.mpr fun w _ k => h w (by simpa using k)
  intro h ν k
  exact (h ν).eq_zero (k _ rfl)

/-- The input to the price formula, with indices forgotten. -/
def marked (H : Set (FiniteLaw X)) :=
  (fun μ : FiniteLaw X => (μ.val,μ.price)) '' H

def Available (H : Set (FiniteLaw X)) (u : FiniteLaw X) :=
  u = 0 ∨ ∃ μ ∈ H, μ.IsPiece u

theorem Total.series (h : Total H) (ν : FiniteLaw X) :
    ∃ f : ℕ → FiniteLaw X, (∀ i, Available H (f i)) ∧ ν.IsSeries f := by
  obtain ⟨ρ,τ,f,e,m,k,t⟩ := exhaust (Available H) (.inl rfl) ν
  have z := h τ fun μ a =>
    singular_of_no_piece fun _ b => t _ (.inr ⟨_,a,b⟩)
  rw [z,add_zero] at e
  exact ⟨_,m,e ▸ IsSeries.of_prices k⟩

theorem total_iff_series :
    Total H ↔ ∀ ν : FiniteLaw X, ∃ f : ℕ → FiniteLaw X,
      (∀ i, Available H (f i)) ∧ ν.IsSeries f := by
  refine ⟨Total.series,fun h ν k => ?_⟩
  obtain ⟨f,m,s⟩ := h ν
  have z (i) : f i = 0 := by
    rcases m i with z|⟨μ,a,t⟩
    · exact z
    exact k μ a _ (s.term_le _) t.le
  exact ext fun x => by simp [s x,z]

theorem certificate_le (w : Certificate plus atZero (marked H) x p t) : t ≤ p x := by
  induction w with
  | zero => exact bot_le
  | quote h k =>
    obtain ⟨μ,_,e⟩ := h
    cases e
    obtain ⟨v,rfl,_,rfl⟩ := sound_quote k
    exact le_rfl
  | sum _ _ l r => exact add_le_add l r

theorem Available.cert (h : Available H ν) (x : X) :
    Certificate plus atZero (marked H) x ν.val (ν x) := by
  rcases h with rfl|⟨μ,a,k⟩
  · exact .zero _
  exact .quote ⟨μ,a,rfl⟩ (k.quoted _)

theorem Total.le_certified (h : Total H) (k : summand plus ν.val p) (x : X) :
    ν x ≤ certified plus atZero (marked H) x p := by
  obtain ⟨f,m,s⟩ := h.series ν
  have q (n) :
      Certificate plus atZero (marked H) x (prefixLaw f n).val (prefixLaw f n x) := by
    induction n with
    | zero =>
      rw [prefixLaw,Finset.sum_range_zero]
      exact .zero _
    | succ i ih =>
      rw [prefixLaw,Finset.sum_range_succ]
      exact .sum ih ((m i).cert _)
  rw [s.eval]
  exact iSup_le fun i => le_iSup₂_of_le (prefixLaw f i x)
    ⟨_,summand_trans (summand_iff.mpr (s.prefix_le _)) k,q i⟩ le_rfl

theorem Total.read (h : Total H) (p : SigmaValuation X) (x : X) :
    recoverPrice plus atZero (marked H) x p = p x := by
  unfold recoverPrice
  split
  next e => exact (not_ne_iff.mp (mt covered_finite (exposed_iff.mp e))).symm
  next e =>
    have c := not_not.mp (mt exposed_iff.mpr e)
    refine le_antisymm (iSup₂_le ?_) ?_
    · rintro t ⟨q,k,b⟩
      exact (certificate_le b).trans (le_of_summand k x)
    conv_lhs => rw [covered_observable c]
    apply iSup_le
    intro u
    have t : summand plus (p.patchLawAt u).val p :=
      ⟨p.increment u.val u.property (sup_inf_left u.val),SigmaValuation.ext fun y =>
        (add_comm _ _).trans (p.increment_add _ _ _ y)⟩
    exact h.le_certified t x

end SigmaValuation.FiniteLaw
end
