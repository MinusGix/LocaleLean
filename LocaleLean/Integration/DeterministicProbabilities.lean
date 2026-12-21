/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.TransportProbability

/-! # Characterizing σ-locale maps using only fair mixing and zero agreement

Preserve fair mixtures and the relation, and lift every fair split of
each output to a fair split of the given input. These three conditions
are necessary and sufficient. There is no topology in the test.
-/

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice NullMixtures
noncomputable section

namespace NullMixtures
variable {D E H : Type*} {m : D → D → D} {n : E → E → E} {k : H → H → H}
  {R : D → D → Prop} {T : E → E → Prop} {V : H → H → Prop}
  {F : D → E} {G : E → H}

/-- An intrinsic test using just the two operations of interest. -/
structure Deterministic (m : D → D → D) (R : D → D → Prop)
    (n : E → E → E) (T : E → E → Prop) (F : D → E) : Prop where
  affine : ∀ p q, F (m p q) = n (F p) (F q)
  respects : ∀ p q, R p q → T (F p) (F q)
  lifts : Lifts m n F

theorem Deterministic.comp (b : Deterministic n T k V G) (a : Deterministic m R n T F) :
    Deterministic m R k V (G ∘ F) where
  affine p q := by simp only [Function.comp_apply,a.affine,b.affine]
  respects _ _ h := b.respects _ _ (a.respects _ _ h)
  lifts := by
    intro p x y t
    obtain ⟨q,r,e,l,u⟩ := b.lifts _ _ _ t
    obtain ⟨s,v,d,i,j⟩ := a.lifts _ _ _ e
    exact ⟨s,v,d,(congrArg G i).trans l,(congrArg G j).trans u⟩

theorem IsIso.deterministic {e : D ≃ E} (h : IsIso m R n T e) :
    Deterministic m R n T e := by
  refine ⟨h.affine,fun p q => (h.rel p q).mp,?_⟩
  intro p x y t
  exact ⟨e.symm x,e.symm y,e.injective (by rw [h.affine]; simpa using t),
    e.apply_symm_apply _,e.apply_symm_apply _⟩

end NullMixtures

namespace ProbabilityLaw
variable {L M : Type*} [SigmaCompleteLattice L] [SigmaCompleteLattice M]
  {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
  {i : X → L} {j : Y → M}
  {R : ProbabilityLaw L → ProbabilityLaw L → Prop}
  {T : ProbabilityLaw M → ProbabilityLaw M → Prop}
  {F : ProbabilityLaw L → ProbabilityLaw M}

namespace Model
variable (a : Model i R) (b : Model j T)
include a b

theorem lifts_of_hom (d : Full i) (g : Y →σ X)
    (e : ∀ p y, F p (j y) = p (i (g y))) : Lifts mix mix F := by
  have natural (p) :
      transport (SigmaSublocale.coframe_pullback g) (a.read p) = b.read (F p) := by
    ext y
    rw [transport_pullback,read_apply,read_apply,e]
  intro p x y k
  have t := natural p
  rw [k,b.read_mix] at t
  obtain ⟨u,v,l,r,s⟩ := lifts_transport _ _ _ _ t
  obtain ⟨q,rfl⟩ := (a.equiv d).surjective u
  obtain ⟨z,rfl⟩ := (a.equiv d).surjective v
  refine ⟨q,z,a.read_injective ?_,b.read_injective ?_,b.read_injective ?_⟩
  · rw [a.read_mix]; exact l
  · exact (natural q).symm.trans r
  exact (natural z).symm.trans s

variable (μ : SigmaValuation X) (faith : Random.IsFaithful μ)
include faith

theorem map_of_deterministic (k : Deterministic mix R mix T F) : IsMap mix R mix T F :=
  ⟨k.affine,(a.pre_iff_relation b μ faith k.affine).mpr k.respects,
    fun W _ => k.lifts.reflects W⟩

theorem deterministic_of_hom (d : Full i) (g : Y →σ X)
    (e : ∀ p y, F p (j y) = p (i (g y))) : Deterministic mix R mix T F := by
  have k := a.map_of_prices b (g := g) e
  exact ⟨k.affine,(a.pre_iff_relation b μ faith k.affine).mp k.pre,a.lifts_of_hom b d g e⟩

theorem deterministic_iff (d : Full i) :
    Deterministic mix R mix T F ↔ ∃! g : Y →σ X, ∀ p y, F p (j y) = p (i (g y)) :=
  ⟨fun h => (a.map_iff b).mp (a.map_of_deterministic b μ faith h),
    fun ⟨g,e,_⟩ => a.deterministic_of_hom b μ faith d g e⟩

end Model

theorem deterministic_iff {K : ProbabilityLaw X → ProbabilityLaw Y}
    (μ : SigmaValuation X) [μ.IsFiniteValuation] (f : Random.IsFaithful μ)
    (ν : SigmaValuation Y) [ν.IsFiniteValuation] (g : Random.IsFaithful ν) :
    Deterministic mix Same mix Same K ↔ ∃! h : Y →σ X, ∀ p y, K p y = p (h y) :=
  (open_model μ f).deterministic_iff (open_model ν g) μ f full_self

/-- The lifting condition excludes a map outputting a fixed nontrivial
lottery. It preserves midpoints and the zero relation. -/
theorem constant_noise (p : ProbabilityLaw L) (q r : ProbabilityLaw M) (ne : q ≠ r) :
    let K := fun _ : ProbabilityLaw L => mix q r
    (∀ x y, K (mix x y) = mix (K x) (K y)) ∧
    (∀ x y, Same x y → Same (K x) (K y)) ∧ ¬ Lifts mix mix K := by
  refine ⟨fun _ _ => ext fun x => (double (mix q r) x).symm,fun _ _ _ _ => Iff.rfl,fun k => ?_⟩
  obtain ⟨_,_,_,u,v⟩ := k p q r rfl
  exact ne (u.symm.trans v)

end ProbabilityLaw
end
