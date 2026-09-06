/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.Signed

/-! # Transport of simple integrals along measure-preserving maps -/

universe u
namespace LocaleLean.Integration
open Reals
open scoped ENNReal
variable {X Y : Type u} [SigmaFrame X] [SigmaFrame Y]

/-- Transport both halves of a complemented element. -/
def Clopen.map (h : X →σ Y) (S : Clopen X) : Clopen Y where
  elt := h S.elt
  compl := h S.compl
  isCompl' := ⟨disjoint_iff.mpr (by rw [← h.map_inf, S.isCompl'.disjoint.eq_bot,
    h.map_bot]), codisjoint_iff.mpr (by rw [← h.map_sup, S.isCompl'.codisjoint.eq_top,
    h.map_top])⟩

@[simp] theorem Clopen.pullback_char (h : X →σ Y) (S : Clopen X) :
    C.pullback h S.χ = (S.map h).χ := by
  apply Reals.hom_ext
  intro p q
  change h (S.χ (gen p q)) = (S.map h).χ (gen p q)
  simp only [Clopen.χ_gen, Clopen.charFun_apply, Clopen.partialChar]
  split_ifs <;> simp [Clopen.map, h.map_sup, h.map_bot]

/-- Transport the cells, retaining their rational coefficients. -/
def SimpleRep.mapClopens (h : X →σ Y) (s : SimpleRep X) : SimpleRep Y :=
  s.map fun a => (a.1, a.2.map h)

@[simp] theorem SimpleRep.eval_mapClopens (h : X →σ Y) (s : SimpleRep X) :
    (s.mapClopens h).eval = C.pullback h s.eval := by
  induction s with
  | nil => exact (C.pullback_ofReal h 0).symm
  | cons a s ih =>
    rcases a with ⟨q, S⟩
    simp only [mapClopens, List.map_cons, eval_cons] at ih ⊢
    simp only [C.smul_def]
    change _ = h.comp (C.add _ _)
    rw [C.comp_add]
    change _ = h.comp (C.mul (C.ofReal (q : ℝ)) S.χ) + h.comp (eval s)
    rw [C.comp_mul]
    change _ = C.pullback h (C.ofReal _) * C.pullback h S.χ + C.pullback h (eval s)
    rw [C.pullback_ofReal, Clopen.pullback_char, ih]

theorem SimpleRep.Nonneg.mapClopens {s : SimpleRep X} (hs : s.Nonneg) (h : X →σ Y) :
    (s.mapClopens h).Nonneg := by
  rintro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  exact hs b hb

theorem IsSimple.pullback {f : C X} (hf : IsSimple f) (h : X →σ Y) :
    IsSimple (C.pullback h f) := by
  obtain ⟨s, rfl⟩ := hf
  exact ⟨s.mapClopens h, s.eval_mapClopens h⟩

theorem IsNonnegSimple.pullback {f : C X} (hf : IsNonnegSimple f) (h : X →σ Y) :
    IsNonnegSimple (C.pullback h f) := by
  obtain ⟨s, _, hn, rfl⟩ := hf
  rw [← s.eval_mapClopens h]
  exact .of_rep (hn.mapClopens h)

/-- A map preserving the measure of every open preserves nonnegative simple integrals. -/
theorem simpleIntegral_pullback (μ : SigmaValuation X) (ν : SigmaValuation Y)
    (h : X →σ Y) (hm : ∀ a, ν (h a) = μ a) {f : C X} (hf : IsNonnegSimple f) :
    simpleIntegral ν (C.pullback h f) (hf.pullback h) = simpleIntegral μ f hf := by
  obtain ⟨s, hd, hn, he⟩ := hf
  have hs : IsNonnegSimple f := ⟨s, hd, hn, he⟩
  rw [simpleIntegral_eq_weightedSum_of_nonneg ν _ (hn.mapClopens h)
    ((s.eval_mapClopens h).trans (congrArg (C.pullback h) he))]
  have hw : ∀ t : SimpleRep X, (t.mapClopens h).weightedSum ν = t.weightedSum μ := by
    intro t
    induction t with
    | nil => rfl
    | cons a t ih =>
      simp only [SimpleRep.mapClopens, List.map_cons, SimpleRep.weightedSum_cons] at ih ⊢
      change _ * ν (h a.2.elt) + _ = _
      rw [hm, ih]
  exact (hw s).trans (simpleIntegral_eq_weightedSum_of_nonneg μ hs hn he).symm

/-- Absolute integrability is retained by a measure-preserving map. -/
theorem SimpleIntegrable.pullback {μ : SigmaValuation X} {ν : SigmaValuation Y}
    {f : C X} (hf : SimpleIntegrable μ f) (h : X →σ Y)
    (hm : ∀ a, ν (h a) = μ a) : SimpleIntegrable ν (C.pullback h f) := by
  refine ⟨hf.isSimple.pullback h, ?_⟩
  have he := simpleIntegral_pullback μ ν h hm hf.isSimple.isNonnegSimple_abs
  simp only [C.abs_pullback] at he
  exact he.trans_ne hf.abs_finite

/-- For a source simple function, absolute integrability is equivalent on both sides. -/
theorem simpleIntegrable_pullback_iff (μ : SigmaValuation X) (ν : SigmaValuation Y)
    (h : X →σ Y) (hm : ∀ a, ν (h a) = μ a) {f : C X} (hf : IsSimple f) :
    SimpleIntegrable ν (C.pullback h f) ↔ SimpleIntegrable μ f := by
  constructor
  · intro hg
    refine ⟨hf, ?_⟩
    have he := simpleIntegral_pullback μ ν h hm hf.isNonnegSimple_abs
    simp only [C.abs_pullback] at he
    exact he.symm.trans_ne hg.abs_finite
  · exact fun hg => hg.pullback h hm

/-- Signed simple integration commutes with a measure-preserving map. -/
theorem signedSimpleIntegral_pullback (μ : SigmaValuation X) (ν : SigmaValuation Y)
    (h : X →σ Y) (hm : ∀ a, ν (h a) = μ a) {f : C X} (hf : SimpleIntegrable μ f) :
    signedSimpleIntegral ν (C.pullback h f) (hf.pullback h hm) =
      signedSimpleIntegral μ f hf := by
  have hp := simpleIntegral_pullback μ ν h hm hf.isSimple.isNonnegSimple_posPart
  have hn := simpleIntegral_pullback μ ν h hm hf.isSimple.isNonnegSimple_negPart
  simp only [C.posPart_pullback] at hp
  simp only [C.negPart_pullback] at hn
  unfold signedSimpleIntegral
  rw [hp, hn]

end LocaleLean.Integration
