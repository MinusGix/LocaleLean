/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.Integral
import LocaleLean.Reals.Lattice
import LocaleLean.SigmaFrame.Quotient

/-! # Analytic order and integration of simple functions

Restriction to a partition cell turns a simple function into its coefficient.
This connects the pointfree analytic order to finite rational comparisons.
-/

universe u
namespace LocaleLean.Integration
open Reals
variable {X : Type u} [SigmaFrame X]

private theorem pullback_mul {Y : Type u} [SigmaFrame Y] (h : X →σ Y) (f g : C X) :
    C.pullback h (f * g) = C.pullback h f * C.pullback h g := by
  change h.comp ((SigmaFrame.Tensor.lift f g).comp mulHom) = _
  rw [← SigmaFrameHom.comp_assoc, SigmaFrame.Tensor.comp_lift]
  rfl

private theorem pullback_smul {Y : Type u} [SigmaFrame Y] (h : X →σ Y) (r : ℝ) (f : C X) :
    C.pullback h (r • f) = r • C.pullback h f := by
  simp only [C.smul_def]
  rw [pullback_mul, C.pullback_ofReal]

namespace Clopen

/-- Restriction to the open sublocale determined by a clopen. -/
noncomputable def restrict (U : Clopen X) : X →σ (SigmaSublocale.openSub U.elt).Quotient :=
  SigmaSublocale.Quotient.mkHom _

theorem restrict_char_self (U : Clopen X) : C.pullback U.restrict U.χ = 1 := by
  change C.pullback U.restrict U.χ = C.ofReal 1
  rw [← C.pullback_ofReal U.restrict 1]
  apply Reals.hom_ext
  intro p q
  change SigmaSublocale.Quotient.mk _ (U.χ (gen p q)) =
    SigmaSublocale.Quotient.mk _ ((1 : C X) (gen p q))
  apply SigmaSublocale.Quotient.mk_eq_mk.mpr
  change U.χ (gen p q) ⊓ U.elt = (1 : C X) (gen p q) ⊓ U.elt
  rw [χ_gen]
  change ((if p < 1 ∧ 1 < q then U.elt else ⊥) ⊔
    (if p < 0 ∧ 0 < q then U.compl else ⊥)) ⊓ U.elt = _
  change _ = (C.ofReal 1 : C X) (gen p q) ⊓ U.elt
  by_cases h : p < 1 ∧ 1 < q
  · have hr : (p : ℝ) < 1 ∧ 1 < (q : ℝ) := by exact_mod_cast h
    rw [if_pos h, C.ofReal_gen_of_mem 1 p q hr]
    simp
  · have hr : ¬ ((p : ℝ) < 1 ∧ 1 < (q : ℝ)) := by exact_mod_cast h
    rw [if_neg h, C.ofReal_gen_of_not_mem 1 p q hr]
    split_ifs <;> simp [inf_comm, U.isCompl'.inf_eq_bot]

theorem restrict_le_iff (U : Clopen X) (x y : X) :
    U.restrict x ≤ U.restrict y ↔ x ⊓ U.elt ≤ y ⊓ U.elt := by
  change (x ⊓ y) ⊓ U.elt = x ⊓ U.elt ↔ _
  rw [← inf_eq_left (a := x ⊓ U.elt)]
  have h : (x ⊓ y) ⊓ U.elt = (x ⊓ U.elt) ⊓ (y ⊓ U.elt) := by
    simp [inf_left_comm, inf_comm]
  rw [h]

theorem restrict_nontrivial {U : Clopen X} (hU : U ≠ ⊥) :
    Nontrivial (SigmaSublocale.openSub U.elt).Quotient := by
  apply nontrivial_of_ne (U.restrict ⊥) (U.restrict ⊤)
  intro h
  have he := SigmaSublocale.Quotient.mk_eq_mk.mp h
  change (⊥ : X) ⊓ U.elt = ⊤ ⊓ U.elt at he
  apply hU
  apply Clopen.ext
  simpa using he.symm

end Clopen

namespace SimpleRep

/-- On any subcell, a partition function restricts to its rational coefficient. -/
theorem restrict_eval_of_mem {s : SimpleRep X}
    (hs : s.Pairwise (fun a b => Disjoint a.2 b.2)) {a : ℚ × Clopen X}
    (ha : a ∈ s) {U : Clopen X} (hU : U ≤ a.2) :
    C.pullback U.restrict s.eval = C.ofReal (a.1 : ℝ) := by
  have h := congrArg (C.pullback U.restrict) (eval_mul_char_of_mem hs ha hU)
  rw [pullback_mul, pullback_smul, U.restrict_char_self, mul_one] at h
  simpa [C.smul_def] using h

/-- Analytic comparison forces coefficient comparison on each nonempty overlap. -/
theorem coeff_le_on_overlap {s t : SimpleRep X}
    (hs : s.Pairwise (fun a b => Disjoint a.2 b.2))
    (ht : t.Pairwise (fun a b => Disjoint a.2 b.2)) (h : C.AnLE' s.eval t.eval)
    {a b : ℚ × Clopen X} (ha : a ∈ s) (hb : b ∈ t) (hne : a.2 ⊓ b.2 ≠ ⊥) :
    a.1 ≤ b.1 := by
  let U := a.2 ⊓ b.2
  let := Clopen.restrict_nontrivial hne
  have ho := C.pullback_anMono U.restrict h.1
  rw [restrict_eval_of_mem hs ha inf_le_left,
    restrict_eval_of_mem ht hb inf_le_right] at ho
  have hr := (C.ofReal_AnLE_ofReal_iff _ _).mp ho
  exact_mod_cast hr

private theorem le_of_cover {s : SimpleRep X} (hs : cover s = ⊤) {x y : X}
    (h : ∀ a ∈ s, x ⊓ a.2.elt ≤ y) : x ≤ y := by
  have aux : ∀ (t : SimpleRep X), (∀ a ∈ t, x ⊓ a.2.elt ≤ y) → x ⊓ (cover t).elt ≤ y := by
    intro t ht
    induction t with
    | nil => change x ⊓ ⊥ ≤ y; simp
    | cons a t ih =>
      change x ⊓ (a.2.elt ⊔ (cover t).elt) ≤ y
      rw [inf_sup_left]
      exact sup_le (ht a List.mem_cons_self)
        (ih (fun b hb => ht b (List.mem_cons_of_mem _ hb)))
  simpa [hs] using aux s h

/-- Equality of functions can be checked after restriction to every cell of a cover. -/
theorem eq_of_restrict_eq {s : SimpleRep X} (hs : cover s = ⊤) {f g : C X}
    (h : ∀ a ∈ s, C.pullback a.2.restrict f = C.pullback a.2.restrict g) : f = g := by
  ext V
  apply le_antisymm
  · apply le_of_cover hs
    intro a ha
    have he := congrArg (fun k : C _ => k V) (h a ha)
    exact ((a.2.restrict_le_iff _ _).mp he.le).trans inf_le_left
  · apply le_of_cover hs
    intro a ha
    have he := congrArg (fun k : C _ => k V) (h a ha)
    exact ((a.2.restrict_le_iff _ _).mp he.ge).trans inf_le_left

private theorem constants_anLE {Y : Type u} [SigmaFrame Y] {x y : ℝ} (h : x ≤ y) :
    C.AnLE' (C.ofReal x : C Y) (C.ofReal y) := by
  constructor
  · intro p
    rw [C.ofReal_upperRay, C.ofReal_upperRay]
    exact SigmaFrameHomClass.monotone (propEmbed Y) (fun hp => hp.trans_le h)
  · intro q
    rw [C.ofReal_lowerRay, C.ofReal_lowerRay]
    exact SigmaFrameHomClass.monotone (propEmbed Y) (fun hq => h.trans_lt hq)

/-- The analytic order is exactly coefficient order on nonempty partition overlaps. -/
theorem eval_anLE_iff_coeff_le_on_overlaps {s t : SimpleRep X}
    (hs : IsDisjointCover s) (ht : IsDisjointCover t) :
    C.AnLE' s.eval t.eval ↔ ∀ a ∈ s, ∀ b ∈ t, a.2 ⊓ b.2 ≠ ⊥ → a.1 ≤ b.1 := by
  refine ⟨fun h a ha b hb hne => coeff_le_on_overlap hs.1 ht.1 h ha hb hne, ?_⟩
  intro h
  have localOrder : ∀ a ∈ s, ∀ b ∈ t,
      C.AnLE' (C.pullback (a.2 ⊓ b.2).restrict s.eval)
        (C.pullback (a.2 ⊓ b.2).restrict t.eval) := by
    intro a ha b hb
    by_cases he : a.2 ⊓ b.2 = ⊥
    · constructor <;> intro p <;>
        apply (Clopen.restrict_le_iff _ _ _).mpr <;> simp [he]
    · rw [restrict_eval_of_mem hs.1 ha inf_le_left,
        restrict_eval_of_mem ht.1 hb inf_le_right]
      apply constants_anLE
      exact_mod_cast h a ha b hb he
  have globalOrder : ∀ x y : X,
      (∀ a ∈ s, ∀ b ∈ t, (a.2 ⊓ b.2).restrict x ≤ (a.2 ⊓ b.2).restrict y) → x ≤ y := by
    intro x y hxy
    apply le_of_cover hs.2
    intro a ha
    apply le_of_cover ht.2
    intro b hb
    have hh := (Clopen.restrict_le_iff _ _ _).mp (hxy a ha b hb)
    change x ⊓ (a.2.elt ⊓ b.2.elt) ≤ y ⊓ (a.2.elt ⊓ b.2.elt) at hh
    simpa [inf_assoc] using hh.trans inf_le_left
  constructor
  · intro p
    exact globalOrder _ _ (fun a ha b hb => (localOrder a ha b hb).1 p)
  · intro p
    exact globalOrder _ _ (fun a ha b hb => (localOrder a ha b hb).2 p)

/-- A nonnegative partition expression is nonnegative in the analytic order. -/
theorem eval_nonneg {s : SimpleRep X} (hs : IsDisjointCover s) (hn : Nonneg s) :
    C.AnLE' 0 s.eval := by
  have hz : IsDisjointCover ([(0, ⊤)] : SimpleRep X) :=
    normalizeRaw_isDisjointCover []
  have h := (eval_anLE_iff_coeff_le_on_overlaps hz hs).mpr (by
    intro a ha b hb _
    simp only [List.mem_singleton] at ha
    subst a
    exact hn b hb)
  simpa using h

/-- Nonempty partition cells have nonnegative coefficients exactly when the function does. -/
theorem eval_nonneg_iff {s : SimpleRep X} (hs : IsPartition s) :
    C.AnLE' 0 s.eval ↔ Nonneg s := by
  refine ⟨fun h a ha => ?_, eval_nonneg hs.1⟩
  have hz : IsDisjointCover ([(0, ⊤)] : SimpleRep X) :=
    normalizeRaw_isDisjointCover []
  have ho : C.AnLE' (eval ([(0, ⊤)] : SimpleRep X)) s.eval := by simpa using h
  exact coeff_le_on_overlap hz.1 hs.1.1 ho (a := (0, ⊤)) (by simp) ha
    (by simpa using hs.2 a ha)

private theorem weightedSum_refine_mono (μ : SigmaValuation X) (s t : SimpleRep X)
    (h : ∀ a ∈ s, ∀ b ∈ t, a.2 ⊓ b.2 ≠ ⊥ → a.1 ≤ b.1) :
    weightedSum μ (refineWith (fun q _ => q) s t) ≤
      weightedSum μ (refineWith (fun _ r => r) s t) := by
  have row : ∀ a : ℚ × Clopen X, (∀ b ∈ t, a.2 ⊓ b.2 ≠ ⊥ → a.1 ≤ b.1) →
      weightedSum μ (t.map fun b => (a.1, a.2 ⊓ b.2)) ≤
        weightedSum μ (t.map fun b => (b.1, a.2 ⊓ b.2)) := by
    intro a ha
    clear h s
    induction t with
    | nil => exact le_rfl
    | cons b t ih =>
      change ENNReal.ofReal (a.1 : ℝ) * μ (a.2 ⊓ b.2).elt + _ ≤
        ENNReal.ofReal (b.1 : ℝ) * μ (a.2 ⊓ b.2).elt + _
      apply add_le_add _ (ih (fun c hc => ha c (List.mem_cons_of_mem _ hc)))
      by_cases he : a.2 ⊓ b.2 = ⊥
      · simp [he, μ.map_bot]
      · apply mul_le_mul_left
        apply ENNReal.ofReal_le_ofReal
        exact_mod_cast ha b List.mem_cons_self he
  induction s with
  | nil => exact le_rfl
  | cons a s ih =>
    change weightedSum μ (t.map (fun b => (a.1, a.2 ⊓ b.2)) ++
      refineWith (fun q _ => q) s t) ≤
      weightedSum μ (t.map (fun b => (b.1, a.2 ⊓ b.2)) ++
        refineWith (fun _ r => r) s t)
    rw [weightedSum_append, weightedSum_append]
    exact add_le_add (row a (h a List.mem_cons_self))
      (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

/-- Analytic comparison makes partition valuation sums monotone. -/
theorem weightedSum_mono (μ : SigmaValuation X) {s t : SimpleRep X}
    (hs : IsDisjointCover s) (ht : IsDisjointCover t) (h : C.AnLE' s.eval t.eval) :
    weightedSum μ s ≤ weightedSum μ t := by
  have hh := weightedSum_refine_mono μ s t
    ((eval_anLE_iff_coeff_le_on_overlaps hs ht).mp h)
  rw [weightedSum_refine_left μ s ht, weightedSum_refine_swap,
    weightedSum_refine_left μ t hs] at hh
  exact hh

end SimpleRep

/-- Representation positivity agrees with analytic positivity for simple functions. -/
theorem isNonnegSimple_iff (f : C X) :
    IsNonnegSimple f ↔ IsSimple f ∧ C.AnLE' 0 f := by
  constructor
  · intro hf
    refine ⟨hf.isSimple, ?_⟩
    obtain ⟨s, hs, hn, rfl⟩ := hf
    exact SimpleRep.eval_nonneg hs hn
  · rintro ⟨hf, hn⟩
    obtain ⟨s, hs, rfl⟩ := hf.exists_partition
    exact ⟨s, hs.1, (SimpleRep.eval_nonneg_iff hs).mp hn, rfl⟩

/-- The nonnegative simple integral respects the analytic order. -/
theorem simpleIntegral_mono (μ : SigmaValuation X) {f g : C X}
    (hf : IsNonnegSimple f) (hg : IsNonnegSimple g) (h : C.AnLE' f g) :
    simpleIntegral μ f hf ≤ simpleIntegral μ g hg := by
  apply SimpleRep.weightedSum_mono μ hf.choose_spec.1 hg.choose_spec.1
  simpa only [hf.choose_spec.2.2, hg.choose_spec.2.2] using h

end LocaleLean.Integration
