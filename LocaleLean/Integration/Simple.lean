/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.Characteristic

/-!
# Rational simple functions

`IsSimple f` means that `f : Reals.C X` is a finite rational linear combination
of characteristic functions of clopen elements of `X`. `SimpleRep X` records
such an expression; it is auxiliary representation data, not a new function type.
Representations may overlap, repeat domains, or contain zero coefficients.

Concatenation, coefficient scaling, and pairwise intersection of domains realize
addition, rational scaling, and multiplication in the ambient ring `C X`.
`Integration/Partition.lean` normalizes expressions to disjoint clopen partitions.
Representation-independent integration is a subsequent step; no uniqueness of
these raw representations is asserted.
-/

universe u

namespace LocaleLean.Integration

open Reals

variable {X : Type u} [SigmaFrame X]

/-- A finite expression with rational coefficients and clopen domains. -/
abbrev SimpleRep (X : Type u) [SigmaFrame X] := List (ℚ × Clopen X)

/-- Split an indicator along a clopen and its complement. -/
theorem Clopen.χ_split (S T : Clopen X) :
    S.χ = (S ⊓ T).χ + (S ⊓ Tᶜ).χ := by
  have hdis : Disjoint (S ⊓ T) (S ⊓ Tᶜ) :=
    disjoint_compl_right.mono inf_le_right inf_le_right
  have hsup : (S ⊓ T) ⊔ (S ⊓ Tᶜ) = S := by
    rw [← inf_sup_left, sup_compl_eq_top, inf_top_eq]
  have h := Clopen.χ_sup_of_disjoint (S ⊓ T) (S ⊓ Tᶜ) (by
    change ((S ⊓ T) ⊓ (S ⊓ Tᶜ)).elt = (⊥ : Clopen X).elt
    rw [hdis.eq_bot])
  rw [hsup] at h
  exact h

namespace SimpleRep

/-- Interpret a finite expression in the existing ring of continuous functions. -/
noncomputable def eval (s : SimpleRep X) : C X :=
  (s.map fun t => (t.1 : ℝ) • t.2.χ).sum

@[simp] theorem eval_nil : eval ([] : SimpleRep X) = 0 := rfl

@[simp] theorem eval_cons (q : ℚ) (S : Clopen X) (s : SimpleRep X) :
    eval ((q, S) :: s) = (q : ℝ) • S.χ + eval s := rfl

@[simp] theorem eval_singleton (q : ℚ) (S : Clopen X) :
    eval [(q, S)] = (q : ℝ) • S.χ := by simp

@[simp] theorem eval_append (s t : SimpleRep X) :
    eval (s ++ t) = eval s + eval t := by
  simp [eval, List.sum_append]

/-- Multiply all coefficients by a rational number. -/
def scale (q : ℚ) (s : SimpleRep X) : SimpleRep X :=
  s.map fun t => (q * t.1, t.2)

@[simp] theorem eval_scale (q : ℚ) (s : SimpleRep X) :
    eval (scale q s) = (q : ℝ) • eval s := by
  induction s with
  | nil => simp [scale]
  | cons t s ih =>
    rcases t with ⟨r, S⟩
    change ((q * r : ℚ) : ℝ) • S.χ + eval (scale q s) =
      (q : ℝ) • ((r : ℝ) • S.χ + eval s)
    rw [ih]
    simp only [Rat.cast_mul, mul_smul, smul_add]

/-- Restrict every domain to its intersection with a fixed clopen. -/
def inter (S : Clopen X) (s : SimpleRep X) : SimpleRep X :=
  s.map fun t => (t.1, S ⊓ t.2)

@[simp] theorem eval_inter (S : Clopen X) (s : SimpleRep X) :
    eval (inter S s) = S.χ * eval s := by
  induction s with
  | nil => simp [inter]
  | cons t s ih =>
    rcases t with ⟨q, T⟩
    have hχ : (S ⊓ T).χ = S.χ * T.χ := Clopen.χ_inf S T
    change (q : ℝ) • (S ⊓ T).χ + eval (inter S s) =
      S.χ * ((q : ℝ) • T.χ + eval s)
    rw [ih, hχ]
    simp only [mul_add, mul_smul_comm]

/-- Pairwise multiply coefficients and intersect domains. -/
def mul (s t : SimpleRep X) : SimpleRep X :=
  s.flatMap fun a => scale a.1 (inter a.2 t)

@[simp] theorem eval_mul (s t : SimpleRep X) :
    eval (mul s t) = eval s * eval t := by
  induction s with
  | nil => simp [mul]
  | cons a s ih =>
    rcases a with ⟨q, S⟩
    change eval (scale q (inter S t) ++ mul s t) =
      ((q : ℝ) • S.χ + eval s) * eval t
    simp only [eval_append, eval_scale, eval_inter, ih, add_mul, smul_mul_assoc]

/-- Split each term into its parts inside and outside a clopen. -/
def split (T : Clopen X) (s : SimpleRep X) : SimpleRep X :=
  s.flatMap fun t => [(t.1, t.2 ⊓ T), (t.1, t.2 ⊓ Tᶜ)]

/-- Refining the domains preserves the represented function. -/
@[simp] theorem eval_split (T : Clopen X) (s : SimpleRep X) :
    eval (split T s) = eval s := by
  induction s with
  | nil => rfl
  | cons t s ih =>
    rcases t with ⟨q, S⟩
    change (q : ℝ) • (S ⊓ T).χ + ((q : ℝ) • (S ⊓ Tᶜ).χ + eval (split T s)) =
      (q : ℝ) • S.χ + eval s
    rw [ih, ← add_assoc, ← smul_add, ← Clopen.χ_split]

/-- Refine along any finite list of clopens. -/
def refineAlong (domains : List (Clopen X)) (s : SimpleRep X) : SimpleRep X :=
  domains.foldl (fun t S => split S t) s

@[simp] theorem eval_refineAlong (domains : List (Clopen X)) (s : SimpleRep X) :
    eval (refineAlong domains s) = eval s := by
  induction domains generalizing s with
  | nil => rfl
  | cons S domains ih =>
    change eval (refineAlong domains (split S s)) = eval s
    rw [ih, eval_split]

/-- Reordering terms does not change the represented function. -/
theorem eval_eq_of_perm {s t : SimpleRep X} (h : s.Perm t) : eval s = eval t :=
  (h.map _).sum_eq

end SimpleRep

/-- A rational simple function is represented by finitely many clopen indicators. -/
def IsSimple (f : C X) : Prop := ∃ s : SimpleRep X, s.eval = f

namespace IsSimple

/-- Every finite expression represents a simple function. -/
theorem eval (s : SimpleRep X) : IsSimple s.eval := ⟨s, rfl⟩

@[simp] theorem zero : IsSimple (0 : C X) := ⟨[], SimpleRep.eval_nil⟩

/-- Rational multiples of characteristic functions are simple. -/
theorem smul_char (q : ℚ) (S : Clopen X) : IsSimple ((q : ℝ) • S.χ) :=
  ⟨[(q, S)], SimpleRep.eval_singleton q S⟩

@[simp] theorem char (S : Clopen X) : IsSimple S.χ := by
  simpa using smul_char (1 : ℚ) S

/-- Every rational constant is simple, including on the trivial σ-frame. -/
theorem ofRat (q : ℚ) : IsSimple (C.ofReal (q : ℝ) : C X) := by
  simpa [C.smul_def] using smul_char q (⊤ : Clopen X)

@[simp] theorem one : IsSimple (1 : C X) := by
  simpa using char (⊤ : Clopen X)

theorem add {f g : C X} (hf : IsSimple f) (hg : IsSimple g) : IsSimple (f + g) := by
  obtain ⟨s, rfl⟩ := hf
  obtain ⟨t, rfl⟩ := hg
  exact ⟨s ++ t, SimpleRep.eval_append s t⟩

/-- Closure under rational scaling, expressed through the existing real action. -/
theorem rat_smul (q : ℚ) {f : C X} (hf : IsSimple f) : IsSimple ((q : ℝ) • f) := by
  obtain ⟨s, rfl⟩ := hf
  exact ⟨s.scale q, SimpleRep.eval_scale q s⟩

theorem neg {f : C X} (hf : IsSimple f) : IsSimple (-f) := by
  simpa using hf.rat_smul (-1 : ℚ)

theorem sub {f g : C X} (hf : IsSimple f) (hg : IsSimple g) : IsSimple (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem mul {f g : C X} (hf : IsSimple f) (hg : IsSimple g) : IsSimple (f * g) := by
  obtain ⟨s, rfl⟩ := hf
  obtain ⟨t, rfl⟩ := hg
  exact ⟨s.mul t, SimpleRep.eval_mul s t⟩

/-- Finite sums of simple functions are simple. -/
theorem sum {ι : Type*} (s : Finset ι) (f : ι → C X)
    (hf : ∀ i ∈ s, IsSimple (f i)) : IsSimple (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Prove a property of simple functions by adjoining one indicator term at a time. -/
theorem induction_on {P : C X → Prop} {f : C X} (hf : IsSimple f)
    (hzero : P 0)
    (hstep : ∀ (q : ℚ) (S : Clopen X) (g : C X),
      IsSimple g → P g → P ((q : ℝ) • S.χ + g)) : P f := by
  obtain ⟨s, rfl⟩ := hf
  induction s with
  | nil => exact hzero
  | cons t s ih => exact hstep t.1 t.2 (SimpleRep.eval s) (eval s) ih

/-- The usual finite characteristic-function formula produces a simple function. -/
theorem sum_smul_char {ι : Type*} (s : Finset ι) (q : ι → ℚ) (S : ι → Clopen X) :
    IsSimple (∑ i ∈ s, (q i : ℝ) • (S i).χ) :=
  sum s _ fun i _ => smul_char (q i) (S i)

end IsSimple

/-- Rational simple functions form a subring of the existing function ring. -/
noncomputable def simpleSubring (X : Type u) [SigmaFrame X] : Subring (C X) where
  carrier := {f | IsSimple f}
  zero_mem' := IsSimple.zero
  one_mem' := IsSimple.one
  add_mem' := IsSimple.add
  neg_mem' := IsSimple.neg
  mul_mem' := IsSimple.mul

@[simp] theorem mem_simpleSubring (f : C X) : f ∈ simpleSubring X ↔ IsSimple f := Iff.rfl

end LocaleLean.Integration
