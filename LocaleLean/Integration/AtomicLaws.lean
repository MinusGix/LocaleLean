/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.FaithfulRegions
import LocaleLean.SigmaSublocale.KernelPresentation

/-! # Countable covers by atoms and measures on the region lattice

On a coframe covered by countably many atoms, a finite σ-valuation
can charge only the complemented atoms. It is determined by their
weights. Countability is crucial for the stable continuity argument.
-/

namespace SigmaValuation
open SigmaCompleteLattice
open scoped ENNReal
variable {L : Type*} [Order.Coframe L] (ν : SigmaValuation L)

theorem StablySigmaContinuous.cover {ν : SigmaValuation L} (stable : ν.StablySigmaContinuous)
    {a : ℕ → L} (cov : σSup a = ⊤) (x : L) :
    ν x = ⨆ i, ν (x ⊓ partialSup a i) := by
  have eq := stable x _ (partialSup_mono a)
  rwa [← σSup_eq_σSup_partialSup,cov,inf_top_eq] at eq

theorem StablySigmaContinuous.on_cover {ν : SigmaValuation L} (stable : ν.StablySigmaContinuous)
    {a : ℕ → L} (cov : σSup a = ⊤) {x : L} (h : ∀ i, ν (x ⊓ a i) = 0) :
    ν x = 0 := by
  have z (n : ℕ) : ν (x ⊓ partialSup a n) = 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [partialSup_succ,inf_sup_left]
      exact bot_unique ((ν.map_sup _ _).trans (by rw [h n,ih,add_zero]; exact le_rfl))
  rw [stable.cover cov x]
  simp only [z,iSup_const]

/-- A positive atom is indispensable for any countable cover. -/
theorem StablySigmaContinuous.hit {ν : SigmaValuation L} (stable : ν.StablySigmaContinuous)
    {a : ℕ → L} (cov : σSup a = ⊤) {p : L} (atom : IsAtom p) (pos : ν p ≠ 0) :
    ∃ i, p ≤ a i := by
  by_contra! bad
  apply pos
  refine stable.on_cover cov fun i => ?_
  rw [(atom.le_iff.mp inf_le_left).resolve_right (fun e => bad i (e.ge.trans inf_le_right)),
    ν.map_bot]

variable {a : ℕ → L} (atoms : ∀ i, IsAtom (a i)) (cov : σSup a = ⊤)
include atoms cov

theorem StablySigmaContinuous.complemented {ν : SigmaValuation L}
    (stable : ν.StablySigmaContinuous) {p : L} (atom : IsAtom p) (pos : ν p ≠ 0) :
    IsComplemented p := by
  classical
  let b i := if a i = p then ⊥ else a i
  have full : p ⊔ σSup b = ⊤ := by
    apply top_unique
    rw [← cov]
    apply σSup_le
    intro i
    by_cases eq : a i = p
    · exact eq.le.trans le_sup_left
    exact (show a i ≤ b i by simp [b,eq]).trans ((le_σSup b i).trans le_sup_right)
  refine ⟨σSup b,IsCompl.of_eq ((atom.le_iff.mp inf_le_left).resolve_right ?_) full⟩
  intro eq
  have high := top_unique (full.ge.trans (sup_le (eq.ge.trans inf_le_right) le_rfl))
  obtain ⟨i,sub⟩ := stable.hit high atom pos
  by_cases e : a i = p
  · exact atom.ne_bot (bot_unique (sub.trans (by simp [b,e])))
  exact e (((atoms i).le_iff.mp (sub.trans (by simp [b,e]))).resolve_left atom.ne_bot).symm

theorem StablySigmaContinuous.zero_of_no_complemented_atoms {ν : SigmaValuation L}
    (stable : ν.StablySigmaContinuous) (none : ∀ p : L, IsAtom p → ¬ IsComplemented p)
    (x : L) : ν x = 0 := by
  refine stable.on_cover cov fun i => bot_unique ((ν.mono inf_le_right).trans ?_)
  exact (Classical.byContradiction fun pos => none _ (atoms i)
    (stable.complemented atoms cov (atoms i) pos) : ν (a i) = 0).le

/-- Finite valuations agree if their weights on the complemented atoms do. -/
theorem ext_complemented_atoms [ν.IsFiniteValuation] (ρ : SigmaValuation L)
    [ρ.IsFiniteValuation] (agree : ∀ p, IsAtom p → IsComplemented p → ν p = ρ p) :
    ν = ρ := by
  have same (i) : ν (a i) = ρ (a i) := by
    by_cases h : IsComplemented (a i)
    · exact agree _ (atoms i) h
    have z (μ : SigmaValuation L) [μ.IsFiniteValuation] : μ (a i) = 0 :=
      Classical.byContradiction fun pos => h
        (μ.stablySigmaContinuous_of_finite.complemented atoms cov (atoms i) pos)
    rw [z ν,z ρ]
  have cut (x : L) (i) : ν (x ⊓ a i) = ρ (x ⊓ a i) := by
    rcases (atoms i).le_iff.mp (inf_le_right (a := x)) with eq|eq
    · rw [eq,ν.map_bot,ρ.map_bot]
    rw [eq,same]
  ext x
  rw [ν.stablySigmaContinuous_of_finite.cover cov,ρ.stablySigmaContinuous_of_finite.cover cov]
  apply iSup_congr
  intro i
  induction i with
  | zero => simp
  | succ n ih =>
    rw [partialSup_succ,inf_sup_left]
    have cap : ν (x ⊓ a n ⊓ (x ⊓ partialSup a n)) = ρ (x ⊓ a n ⊓ (x ⊓ partialSup a n)) := by
      rw [inf_inf_inf_comm,inf_idem,inf_comm (a n),← inf_assoc,cut]
    apply (ENNReal.add_left_inj (ν.measure_ne_top (x ⊓ a n ⊓ (x ⊓ partialSup a n)))).mp
    rw [ν.map_sup_add_map_inf,cap,ρ.map_sup_add_map_inf,ih,cut]

end SigmaValuation

namespace SigmaSublocale
variable {X : Type*} [SigmaFrame X]

/-- A complemented atom would require a jump in the order of opens. -/
theorem no_complemented_atom [DenselyOrdered X] (p : SigmaSublocale X)
    (atom : IsAtom p) : ¬ IsComplemented p := by
  rintro ⟨q,k⟩
  obtain ⟨a,b,eq,ne⟩ : ∃ a b, q.rel a b ∧ a ≠ b := by
    by_contra! same
    have tq : q = ⊤ := top_unique fun a b h => same a b h
    exact atom.ne_bot (by simpa only [tq,inf_top_eq] using k.inf_eq_bot)
  have lt : a ⊓ b < a ⊔ b :=
    lt_of_le_not_ge (inf_le_left.trans le_sup_left) (fun le => ne
      (le_antisymm (le_sup_left.trans (le.trans inf_le_right))
        (le_sup_right.trans (le.trans inf_le_left))))
  obtain ⟨c,lo,hi⟩ := exists_between lt
  have e : q.rel (a ⊓ b) (a ⊔ b) := q.trans
    (by simpa using q.inf_congr eq (q.refl b))
    (by simpa using q.sup_congr (q.symm eq) (q.refl b))
  have step {u v : X} (l : a ⊓ b ≤ u) (h : v ≤ a ⊔ b) (lt : u < v) :
      openSub v ⊓ closedSub u = p := by
    have small : q ⊓ openSub v ≤ openSub u :=
      (inf_le_inf_left _ (openSub_mono h)).trans
        (((rel_iff_restrictions q _ _).mp e).ge.trans (inf_le_right.trans (openSub_mono l)))
    have le : openSub v ⊓ closedSub u ≤ p := k.le_left_iff.mpr (Disjoint.symm
      (disjoint_iff.mpr (by
        rw [← inf_assoc]
        exact bot_unique ((inf_le_inf_right _ small).trans (openSub_inf_closedSub_eq_bot _).le))))
    exact (atom.le_iff.mp le).resolve_left fun z =>
      lt.not_ge (openSub_le_openSub_iff.mp
        ((openSub_isCompl_closedSub _).le_left_iff.mpr (disjoint_iff.mpr z)))
  have u := (step le_rfl hi.le lo).ge.trans inf_le_left
  have v := (step lo.le le_rfl hi).ge.trans inf_le_right
  exact atom.ne_bot (bot_unique ((le_inf u v).trans (openSub_inf_closedSub_eq_bot _).le))

end SigmaSublocale
