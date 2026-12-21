/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.SurvivalCriterion
import LocaleLean.Integration.RationalRays

/-! # Realizing a list of dense requirements in a σ-frame

A refinement order with a monotone assignment of nonzero observations
induces a homomorphism to the Booleanization of its lower sets if
countable covers admit local refinements. No generic filter is needed.
-/

open SigmaSublocale SigmaCompleteLattice
noncomputable section
namespace SigmaFrame
variable {X P : Type*} [SigmaFrame X] [Preorder P]

structure ForcingMap (P X : Type*) [Preorder P] [SigmaFrame X] where
  test : P →o X
  ne : ∀ p, test p ≠ ⊥
  covers : ∀ (p : P) (a : ℕ → X), test p ≤ σSup a → ∃ q ≤ p, ∃ n, test q ≤ a n

namespace ForcingMap
variable (M : ForcingMap P X)
local notation "D" => (densestSub : SigmaSublocale (LowerSet P))
local notation "B₀" => SigmaSublocale.Quotient D

def issued (u : X) : LowerSet P :=
  ⟨{p | M.test p ≤ u},fun _ _ h m => (M.test.monotone h).trans m⟩

def out (u : X) : LowerSet P :=
  ⟨{p | ∀ q ≤ p, ¬ M.test q ≤ u},fun _ _ h m q l => m q (l.trans h)⟩

theorem join_mem (a : ℕ → LowerSet P) (p : P) : p ∈ σSup a ↔ ∃ n, p ∈ a n := by
  change p ∈ (⨆ n, a n) ↔ _
  exact SetLike.mem_coe.symm.trans (by rw [LowerSet.coe_iSup]; exact Set.mem_iUnion)

theorem dense_eq {A B : LowerSet P} (h : B ≤ A)
    (r : ∀ p ∈ A, ∃ q ≤ p, q ∈ B) :
    SigmaSublocale.Quotient.mk D A = SigmaSublocale.Quotient.mk D B := by
  apply SigmaSublocale.Quotient.mk_eq_mk.mpr
  apply (densestSub_rel _ _).mpr
  intro V
  refine ⟨fun e => bot_unique ((inf_le_inf_right _ h).trans e.le),fun e => ?_⟩
  apply bot_unique
  intro p m
  obtain ⟨q,l,k⟩ := r p m.1
  change False
  exact (show B ⊓ V ≤ ⊥ from e.le) (show q ∈ B ⊓ V from ⟨k,V.lower l m.2⟩)

theorem top_of_dense (A : LowerSet P) (r : ∀ p, ∃ q ≤ p, q ∈ A) :
    SigmaSublocale.Quotient.mk D A = ⊤ :=
  (dense_eq le_top (fun p _ => r p)).symm.trans SigmaSublocale.Quotient.mk_top

variable (P) in
/-- The Booleanization has a nonempty top when there is a condition. -/
theorem inhabited_top [Nonempty P] : (⊤ : SigmaSublocale B₀) ≠ ⊥ := by
  obtain ⟨p⟩ := ‹Nonempty P›
  intro e
  have k : SigmaSublocale.Quotient.mk D ⊥ = SigmaSublocale.Quotient.mk D ⊤ := by
    change (⊥ : B₀) = ⊤
    exact (show (⊤ : SigmaSublocale B₀).rel ⊥ ⊤ from by rw [e]; trivial)
  have h : (⊤ : LowerSet P) = ⊥ :=
    densestSub_isDense.eq_bot (SigmaSublocale.Quotient.mk_eq_mk.mp k)
  exact (show (⊤ : LowerSet P) ≤ ⊥ from h.le) (show p ∈ (⊤ : LowerSet P) from trivial)

def hom : X →σ B₀ where
  toFun u := SigmaSublocale.Quotient.mk D (M.issued u)
  map_top' := by
    have h : M.issued ⊤ = ⊤ := top_unique fun _ _ => le_top (α := X)
    rw [h,SigmaSublocale.Quotient.mk_top]
  map_bot' := by
    have h : M.issued ⊥ = ⊥ := bot_unique fun p l => (M.ne p (bot_unique l)).elim
    rw [h]
    rfl
  map_inf' u v := by
    rw [SigmaSublocale.Quotient.mk_inf]
    exact congrArg _ (by ext; exact le_inf_iff)
  map_σSup' a := by
    change _ = σSup fun n => SigmaSublocale.Quotient.mkHom D (M.issued (a n))
    rw [← (SigmaSublocale.Quotient.mkHom D).map_σSup]
    apply dense_eq
    · apply σSup_le
      intro n p l
      exact (show M.test p ≤ a n from l).trans (le_σSup _ n)
    intro p h
    obtain ⟨q,l,n,k⟩ := M.covers p a h
    exact ⟨q,l,(join_mem _ q).mpr ⟨n,k⟩⟩

theorem yes (u : X) (m : ∀ p, ∃ q ≤ p, M.test q ≤ u) : M.hom u = ⊤ :=
  top_of_dense (M.issued u) m

theorem forces (a : ℕ → X) (m : ∀ n p, ∃ q ≤ p, M.test q ≤ a n) :
    pullback M.hom (⨅ n, openSub (a n)) = ⊤ := by
  rw [(coframe_pullback _).map_iInf]
  exact top_unique (_root_.le_iInf fun i => by rw [pullback_openSub,M.yes _ (m i),openSub_top])

theorem rejects (a : ℕ → X)
    (m : ∀ p, ∃ q ≤ p, ∃ n, ∀ r ≤ q, ¬ M.test r ≤ a n) :
    pullback M.hom (⨅ n, openSub (a n)) = ⊥ := by
  classical
  let c := SigmaSublocale.Quotient.mkHom D
  let v (n : ℕ) := M.out (a n)
  have e : σSup (fun n => c (v n)) = ⊤ := by
    rw [← c.map_σSup]
    apply top_of_dense
    intro p
    obtain ⟨q,l,k⟩ := m p
    exact ⟨q,l,(join_mem _ q).mpr k⟩
  rw [(coframe_pullback _).map_iInf]
  apply bot_unique
  have h : (⨅ n, closedSub (c (v n))) = ⊥ := by
    have t := closedSub_σSup_iInf (fun n => c (v n))
    rw [SigmaSublocale.iInf_eq_sInf,e] at t
    exact t.symm.trans CongruenceFrame.closedSub_top
  apply le_trans _ h.le
  apply _root_.le_iInf
  intro n
  refine le_trans (_root_.iInf_le _ n) ?_
  rw [pullback_openSub]
  apply (closedSub_isCompl_openSub _).le_left_iff.mpr
  rw [disjoint_iff,← openSub_inf]
  change openSub (c (M.issued (a n)) ⊓ c (M.out (a n))) = ⊥
  have k : M.issued (a n) ⊓ M.out (a n) = ⊥ :=
    bot_unique fun p t => (t.2 p le_rfl t.1).elim
  rw [← c.map_inf,k,c.map_bot,openSub_bot]

end ForcingMap
end SigmaFrame
end
