/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.FiniteTests

/-! # Acquiring countably many clopen tests at finite stages

The opens and the valuation stay fixed. Adjoining a list of decisions
has a universal property in the order of finite test algebras. It also
gives an induction principle for every test the new filtration decides.
-/

namespace LocaleLean.Integration
open SigmaValuation SigmaCompleteLattice
noncomputable section
universe u
variable {X : Type u} [SigmaFrame X] {μ : SigmaValuation X} (faith : Random.IsFaithful μ)

namespace Observation

open Classical in
private def trim {ι : Type} [Fintype ι] (cell : ι → X)
    (dis : Pairwise fun i j => Disjoint (cell i) (cell j)) (cov : Finset.univ.sup cell = ⊤) :
    Observation μ where
  Index := {i // cell i ≠ ⊥}
  cell i := cell i.val
  disjoint _ _ ne := dis fun eq => ne (Subtype.ext eq)
  cover := by
    apply top_unique
    rw [← cov]
    apply Finset.sup_le
    intro i _
    by_cases z : cell i = ⊥
    · exact z.le.trans bot_le
    exact Finset.le_sup (f := fun i : {i // cell i ≠ ⊥} => cell i.val)
      (Finset.mem_univ ⟨i, z⟩)
  positive i z := i.property (faith _ _ bot_le (μ.map_bot.trans z.symm)).symm

def joint (P Q : Observation μ) : Observation μ :=
  trim faith (fun u : P.Index × Q.Index => P.cell u.1 ⊓ Q.cell u.2)
    (by
      intro i j ne
      by_cases e : i.1 = j.1
      · exact (Q.disjoint (fun h => ne (Prod.ext e h))).mono inf_le_right inf_le_right
      exact (P.disjoint e).mono inf_le_left inf_le_left)
    (by
      rw [← Finset.univ_product_univ, Finset.sup_product_left]
      simp_rw [← Finset.sup_inf_distrib_left, Q.cover, inf_top_eq]
      exact P.cover)

theorem joint_left (P Q : Observation μ) : (joint faith P Q).Refines P :=
  fun i => ⟨i.val.1, inf_le_left⟩

theorem joint_right (P Q : Observation μ) : (joint faith P Q).Refines Q :=
  fun i => ⟨i.val.2, inf_le_right⟩

def bit (C : Clopen X) : Observation μ :=
  trim faith (fun b : Bool => if b then C.elt else C.compl)
    (by
      rintro (_ | _) (_ | _) ne
      · exact (ne rfl).elim
      · exact C.isCompl'.symm.disjoint
      · exact C.isCompl'.disjoint
      exact (ne rfl).elim)
    (by
      apply top_unique
      rw [← C.isCompl'.sup_eq_top]
      exact sup_le (Finset.le_sup (f := fun b : Bool => if b then C.elt else C.compl)
        (Finset.mem_univ true)) (Finset.le_sup (f := fun b : Bool => if b then C.elt else C.compl)
          (Finset.mem_univ false)))

theorem bit_decides (C : Clopen X) : (bit faith C).Decides C.elt := by
  rintro ⟨(_ | _), h⟩
  · exact .inr C.isCompl'.symm.disjoint
  exact .inl le_rfl

end Observation

namespace ObservationFiltration
open Observation
variable (F : ObservationFiltration μ) (C : ℕ → Clopen X)

private def stage : ℕ → Observation μ
  | 0 => F.atTime 0
  | n+1 => joint faith (stage n) (joint faith (F.atTime (n+1)) (bit faith (C n)))

private theorem extends_stage {m n : ℕ} (le : m ≤ n) :
    (stage faith F C n).Refines (stage faith F C m) := by
  induction n, le using Nat.le_induction with
  | base => exact self_refines _
  | succ n _ ih =>
    rw [stage]
    exact (joint_left _ _ _).trans ih

/-- Each step retains all the original observations and makes
one additional binary decision. -/
def adjoin : ObservationFiltration μ where
  atTime := stage faith F C
  refine := extends_stage faith F C

theorem subordinate_adjoin : F.Subordinate (adjoin faith F C) := by
  intro n
  refine ⟨n, ?_⟩
  change (stage faith F C n).Refines _
  cases n with
  | zero => exact self_refines _
  | succ n =>
    rw [stage]
    exact (joint_right _ _ _).trans (joint_left _ _ _)

theorem adjoin_test (n : ℕ) : (adjoin faith F C).FiniteTest (C n).elt := by
  refine ⟨n+1, ?_⟩
  change (stage faith F C (n+1)).Decides _
  rw [stage]
  exact (bit_decides faith _).mono ((joint_right _ _ _).trans (joint_right _ _ _))

theorem adjoin_induction {P : X → Prop}
    (old : ∀ U, F.FiniteTest U → P U)
    (yes : ∀ n, P (C n).elt) (no : ∀ n, P (C n).compl)
    (meet : ∀ {U V}, P U → P V → P (U ⊓ V))
    (join : ∀ {U V}, P U → P V → P (U ⊔ V))
    {U : X} (test : (adjoin faith F C).FiniteTest U) : P U := by
  classical
  have seen (n) (i : (F.atTime n).Index) : P ((F.atTime n).cell i) :=
    old _ ⟨n, (F.atTime n).self_refines.decides i⟩
  have basic (n) (i : (stage faith F C n).Index) : P ((stage faith F C n).cell i) := by
    induction n with
    | zero => exact seen _ _
    | succ n ih =>
      revert i
      rw [stage]
      intro i
      refine meet (ih i.val.1) (meet (seen _ i.val.2.val.1) ?_)
      change P (if i.val.2.val.2.val then (C n).elt else (C n).compl)
      split
      · exact yes n
      exact no n
  obtain ⟨n, dec⟩ := test
  change (stage faith F C n).Decides U at dec
  obtain ⟨A, rfl⟩ := dec.finite
  clear dec
  induction A using Finset.induction_on with
  | empty => exact old _ F.finite_bot
  | insert a T _ ih =>
    rw [Finset.sup_insert]
    exact join (basic n a) ih

theorem adjoin_le_iff (G : ObservationFiltration μ) :
    (adjoin faith F C).Subordinate G ↔
      F.Subordinate G ∧ ∀ n, G.FiniteTest (C n).elt := by
  constructor
  · intro le
    exact ⟨(subordinate_adjoin faith F C).trans le,
      fun n => subordinate_iff.mp le _ (adjoin_test faith F C n)⟩
  rintro ⟨le, ok⟩
  exact subordinate_iff.mpr fun _ test =>
    adjoin_induction faith F C (P := G.FiniteTest) (subordinate_iff.mp le)
      ok (fun n => (ok n).opposite (C n).isCompl') FiniteTest.inf FiniteTest.sup test

include faith in
/-- The tests on a countable list of clopens may also be repeated. -/
theorem adjoin_family {ι : Type*} [Countable ι] [Nonempty ι] (D : ι → Clopen X) :
    ∃ H : ObservationFiltration μ, F.Subordinate H ∧ (∀ i, H.FiniteTest (D i).elt) ∧
      ∀ G : ObservationFiltration μ, F.Subordinate G →
        (∀ i, G.FiniteTest (D i).elt) → H.Subordinate G := by
  obtain ⟨e, onto⟩ := exists_surjective_nat ι
  refine ⟨adjoin faith F (D ∘ e), subordinate_adjoin faith F _, fun i => ?_,
    fun G le ok => (adjoin_le_iff faith F _ G).mpr ⟨le, fun n => ok (e n)⟩⟩
  obtain ⟨n, rfl⟩ := onto i
  exact adjoin_test faith F (D ∘ e) n

include faith in
/-- An intermediate Boolean algebra between two presentations is
again the algebra of a presentation. Its countability is automatic. -/
theorem intermediate {G : ObservationFiltration μ} (A : X → Prop)
    (old : ∀ U, F.FiniteTest U → A U) (small : ∀ U, A U → G.FiniteTest U)
    (opp : ∀ {U V}, A U → IsCompl U V → A V)
    (meet : ∀ {U V}, A U → A V → A (U ⊓ V))
    (join : ∀ {U V}, A U → A V → A (U ⊔ V)) :
    ∃ H : ObservationFiltration μ, F.Subordinate H ∧ H.Subordinate G ∧
      ∀ U, H.FiniteTest U ↔ A U := by
  classical
  obtain ⟨T, _, enum⟩ := G.enumerate
  let D (n) := if A (T n) then T n else ⊥
  have ok (n) : A (D n) := by
    unfold D
    split
    · assumption
    exact old _ F.finite_bot
  choose V both using fun n => (small _ (ok n)).complemented
  let K (i) : Clopen X := ⟨D i, V i, both i⟩
  let H := adjoin faith F K
  have le := subordinate_adjoin faith F K
  have sub (U) (h : H.FiniteTest U) : A U :=
    adjoin_induction faith F K old ok (fun n => opp (ok n) (both n)) meet join h
  refine ⟨H, le, subordinate_iff.mpr (fun U h => small _ (sub U h)), fun U => ⟨sub _, ?_⟩⟩
  intro yes
  obtain ⟨n, rfl⟩ := enum _ (small _ yes)
  have bit : H.FiniteTest (D n) := adjoin_test faith F K n
  rwa [show D n = T n from ite_eq_left yes] at bit

include faith in
theorem common_part {G L : ObservationFiltration μ} (g : F.Subordinate G) (l : F.Subordinate L) :
    ∃ H : ObservationFiltration μ, F.Subordinate H ∧
      ∀ U, H.FiniteTest U ↔ G.FiniteTest U ∧ L.FiniteTest U := by
  obtain ⟨H, le, _, eq⟩ := intermediate faith F (G := G)
    (fun U => G.FiniteTest U ∧ L.FiniteTest U)
    (fun U h => ⟨subordinate_iff.mp g U h, subordinate_iff.mp l U h⟩) (fun _ h => h.1)
    (fun h c => ⟨h.1.opposite c, h.2.opposite c⟩)
    (fun h k => ⟨h.1.inf k.1, h.2.inf k.2⟩) (fun h k => ⟨h.1.sup k.1, h.2.sup k.2⟩)
  exact ⟨H, le, eq⟩

end ObservationFiltration
end
end LocaleLean.Integration
