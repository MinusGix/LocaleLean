/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PartitionRows
import LocaleLean.Integration.IdealAvoidance
import LocaleLean.Integration.Adherence
import LocaleLean.Congruence.SpatialSublocale
import LocaleLean.Congruence.Quotient

/-! # Tests for the least dense part of any generalized closed sublocale

No principality assumption is made. An individual test cuts the
generalized closed sublocale by one basic open. The countable
separation property uses the σ-ideal law.
-/

open LocaleLean.Integration Order SigmaCompleteLattice
variable {X : Type*} [SigmaFrame X] {ι : Type*}

/-- The basic opens below any open generate it as a σ-ideal. -/
def SigmaFrame.IsSigmaBasis (b : ι → X) : Prop :=
  ∀ J : SigmaIdeal X, ∀ a : X, (∀ i, b i ≤ a → b i ∈ J) → a ∈ J

theorem SigmaFrame.IsSigmaBasis.of_principal {b : ι → X} (p : HasPrincipalIdeals X)
    (h : ∀ a u : X, (∀ i, b i ≤ a → b i ≤ u) → a ≤ u) : IsSigmaBasis b := by
  intro J a k
  obtain ⟨u,m,g⟩ := p J
  exact J.down_closed (h a u fun i e => g _ (k i e)) m

theorem SigmaFrame.IsSigmaBasis.order {b : ι → X} (h : IsSigmaBasis b) (a u : X)
    (k : ∀ i, b i ≤ a → b i ≤ u) : a ≤ u :=
  SigmaIdeal.mem_principal.mp (h (SigmaIdeal.principal u) a fun i l =>
    SigmaIdeal.mem_principal.mpr (k i l))

namespace SigmaSublocale
variable {b : ι → X} (J : SigmaIdeal X)

theorem mem_star (A : SigmaSublocale X) (x : X) :
    x ∈ generalizedClosedStar A ↔ A.rel x ⊥ := by
  rw [← SigmaIdeal.principal_le_iff, generalizedClosedStar_galois, generalizedClosed_principal,
    le_closedSub_iff_rel_bot]

theorem clear_below (A : SigmaSublocale X) : clearCongr (generalizedClosedStar A) ≤ A := by
  apply (clearCongr_le_iff_isSaturated _ _).mpr
  intro a b h
  rw [mem_star,mem_star]
  exact ⟨A.trans (A.symm h),A.trans h⟩

theorem clear_nonempty {A : SigmaSublocale X} (n : A ≠ ⊥) :
    clearCongr (generalizedClosedStar A) ≠ ⊥ := by
  intro h
  have z := (mem_star A ⊤).mp ((clearCongr_rel_bot _ _).mp
    (show (clearCongr (generalizedClosedStar A)).rel ⊥ ⊤ from by rw [h]; exact trivial))
  exact n (bot_unique fun a b _ => rel_of_rel_bot_top A (A.symm z) a b)

/-- A single locally closed neighbourhood suffices to miss every entry. -/
theorem cut_separate (x : X) (g : ℕ → SigmaSublocale X)
    (d : ∀ n, Disjoint (g n) (openSub x ⊓ generalizedClosed J)) :
    ∃ c : Clopen (SigmaSublocale X), openSub x ⊓ generalizedClosed J ≤ c.elt ∧
      ∀ n, Disjoint (g n) c.elt := by
  have step (n) : ∃ u ∈ J, g n ⊓ openSub x ≤ openSub u := by
    apply J.avoids_generalized.mp
    exact fun _ l r => d n (l.trans inf_le_left) (le_inf (l.trans inf_le_right) r)
  choose u m l using step
  refine ⟨⟨_,_,openSub_isCompl_closedSub x⟩ ⊓
    ⟨_,_,closedSub_isCompl_openSub (σSup u)⟩,
    inf_le_inf_left _ (generalizedClosed_le_closedSub (J.σSup_mem u m)),?_⟩
  intro n A s t
  exact (openSub_isCompl_closedSub (σSup u)).disjoint
    ((le_inf s (t.trans inf_le_left)).trans ((l n).trans (openSub_mono (le_σSup u n))))
    (t.trans inf_le_right)

/-- A test for every basic open that survives. -/
theorem clear_tests (h : SigmaFrame.IsSigmaBasis b) :
    HitTests (clearCongr J)
      (fun i : {i // b i ∉ J} => openSub (b i) ⊓ generalizedClosed J) := by
  refine ⟨fun Y => ⟨fun l i d => ?_,fun k => ?_⟩,fun i => cut_separate J _⟩
  · have s : clearCongr J ≤ closedSub (b i) := by
      apply (openSub_isCompl_closedSub _).le_right_iff.mpr
      exact fun _ u v => d (u.trans l) (le_inf v (u.trans (clearCongr_le_generalizedClosed J)))
    exact i.property ((clearCongr_rel_bot J _).mp
      ((clearCongr J).symm ((le_closedSub_iff_rel_bot _ _).mp s)))
  have step (x y : X) (r : Y.rel x y) (m : x ∈ J) : y ∈ J := by
    apply h J
    intro i e
    by_contra q
    apply k ⟨i,q⟩
    intro A u v
    have l : A ≤ closedSub x ⊓ Y :=
      le_inf (v.trans (inf_le_right.trans (generalizedClosed_le_closedSub m))) u
    rw [(closedSub_inf_eq_iff_rel _ _ _).mpr r] at l
    exact (openSub_isCompl_closedSub y).disjoint
      (v.trans (inf_le_left.trans (openSub_mono e))) (l.trans inf_le_left)
  exact (clearCongr_le_iff_isSaturated _ _).mpr
    fun _ _ r => ⟨step _ _ r,step _ _ (Y.symm r)⟩

end SigmaSublocale
