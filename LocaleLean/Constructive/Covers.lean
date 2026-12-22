/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Constructive.Truth
import LocaleLean.Measure.PointfreeZeroOne

/-! # The topological law without choice

`SigmaSublocale.covers_iff` says that every nonempty open covers the space
under a family of maps exactly when every nonempty stable sublocale is dense.
Its proof uses excluded middle, and it has to: `covers_iff_em` shows that the
statement is equivalent to excluded middle.

The content survives when it is stated for one open at a time. The images of
`U` cover the space exactly when every stable sublocale that misses `U` is
empty (`covers_iff_misses`). Nothing has to be nonempty, and no choice or
excluded middle is used. The family must come with an enumeration.
-/

open SigmaCompleteLattice SigmaSublocale

namespace Constructive
variable {X ι : Type*} [SigmaFrame X] {a : ι → X →σ X}

/-- A sublocale is inside an open exactly when it identifies the open with the
whole space. -/
theorem le_openSub_iff {Z : SigmaSublocale X} {U : X} : Z ≤ openSub U ↔ Z.rel ⊤ U := by
  constructor
  · intro h
    refine h ⊤ U ?_
    change ⊤ ⊓ U = U ⊓ U
    rw [top_inf_eq, inf_idem]
  · intro h x y (e : x ⊓ U = y ⊓ U)
    have k (z : X) : Z.rel z (z ⊓ U) := by
      have l := Z.inf_congr (Z.refl z) h
      rwa [inf_top_eq] at l
    have l := k y
    rw [← e] at l
    exact Z.trans (k x) (Z.symm l)

/-- A sublocale that identifies the empty open with the whole space is empty. -/
theorem eq_bot_of_rel {Z : SigmaSublocale X} (h : Z.rel ⊥ ⊤) : Z = ⊥ := by
  have k (x : X) : Z.rel ⊥ x := by
    have l := Z.inf_congr h (Z.refl x)
    rwa [bot_inf_eq, top_inf_eq] at l
  exact le_antisymm (fun x y _ => Z.trans (Z.symm (k x)) (k y)) bot_le

theorem closedSub_rel_self (W : X) : (closedSub W).rel ⊥ W := by
  change ⊥ ⊔ W = W ⊔ W
  rw [bot_sup_eq, sup_idem]

/-- The closed complement of all images of `U` is stable and misses `U`. If it is empty, the
images cover the space. -/
theorem exists_missing (act : IsActing a) (e : ℕ → ι) (onto : ∀ i, ∃ n, e n = i) (U : X) :
    ∃ Z, Stable a Z ∧ Z.rel ⊥ U ∧ (Z = ⊥ → σSup (fun n => a (e n) U) = ⊤) := by
  have le (i : ι) : a i U ≤ σSup fun n => a (e n) U := by
    obtain ⟨n, rfl⟩ := onto i
    exact le_σSup (fun n => a (e n) U) n
  refine ⟨closedSub (σSup fun n => a (e n) U), ?_, ?_, fun empty => ?_⟩
  · rw [stable_closedSub]
    intro i
    rw [SigmaFrameHom.map_σSup]
    refine σSup_le _ _ fun n => ?_
    obtain ⟨k, hk⟩ := act.comp i (e n)
    exact (hk U).ge.trans (le k)
  · obtain ⟨i, hi⟩ := act.one
    change ⊥ ⊔ _ = U ⊔ _
    rw [bot_sup_eq]
    exact (sup_eq_right.mpr ((hi U).ge.trans (le i))).symm
  · have k : (closedSub (σSup fun n => a (e n) U)).rel ⊥ ⊤ := by
      rw [empty]
      trivial
    change ⊥ ⊔ _ = ⊤ ⊔ _ at k
    rwa [bot_sup_eq, top_sup_eq] at k

/-- **The topological law for one open.** The images of `U` cover the space
exactly when every stable sublocale missing `U` is empty. -/
theorem covers_iff_misses (act : IsActing a) (e : ℕ → ι) (onto : ∀ i, ∃ n, e n = i) (U : X) :
    σSup (fun n => a (e n) U) = ⊤ ↔ ∀ Z, Stable a Z → Z.rel ⊥ U → Z = ⊥ := by
  constructor
  · intro cover Z st h
    have rel (n : ℕ) : Z.rel ⊥ (a (e n) U) := by
      have k := pullback_of_rel (a (e n)) h
      rw [SigmaFrameHom.map_bot] at k
      exact st (e n) _ _ k
    have all := Z.σSup_congr rel
    rw [σSup_const, cover] at all
    exact eq_bot_of_rel all
  · intro empty
    obtain ⟨Z, st, miss, h⟩ := exists_missing act e onto U
    exact h (empty Z st miss)

/-- **The classical law up to double negation.** With "nonempty" and "dense" as in the
classical statement, a double negation in front of the two conclusions is all that is lost. -/
theorem covers_iff_not_not (act : IsActing a) (e : ℕ → ι) (onto : ∀ i, ∃ n, e n = i) :
    (∀ U, U ≠ ⊥ → ¬ ¬ σSup (fun n => a (e n) U) = ⊤) ↔
      ∀ Z, Stable a Z → Z ≠ ⊥ → ∀ U, Z.rel ⊥ U → ¬ ¬ U = ⊥ := by
  constructor
  · exact fun h Z st ne U miss hU => h U hU fun c =>
      ne ((covers_iff_misses act e onto U).mp c Z st miss)
  · intro h U hU no
    obtain ⟨Z, st, miss, k⟩ := exists_missing act e onto U
    exact h Z st (fun empty => no (k empty)) U miss hU

/-- The same for any class of opens. Classically take `P U` to be `U ≠ ⊥`.
Constructively it can be a positivity predicate. -/
theorem covers_iff_dense (act : IsActing a) (e : ℕ → ι) (onto : ∀ i, ∃ n, e n = i)
    (P : X → Prop) :
    (∀ U, P U → σSup (fun n => a (e n) U) = ⊤) ↔
      ∀ Z, Stable a Z → ∀ U, P U → Z.rel ⊥ U → Z = ⊥ :=
  ⟨fun h Z st U p => (covers_iff_misses act e onto U).mp (h U p) Z st,
    fun h U p => (covers_iff_misses act e onto U).mpr fun Z st => h Z st U p⟩

/-- The statement of `SigmaSublocale.covers_iff`, for an enumerated family. -/
def CoversLaw (X : Type) [SigmaFrame X] : Prop :=
  ∀ (ι : Type) (a : ι → X →σ X) (e : ℕ → ι), (∀ i, ∃ n, e n = i) → IsActing a →
    ((∀ U, U ≠ ⊥ → ∃ s : ℕ → ι, σSup (fun n => a (s n) U) = ⊤) ↔
      ∀ Z, Stable a Z → Z ≠ ⊥ → IsDense Z)

/-- On the one-point space, whose opens are the propositions, the classical
statement already gives excluded middle. Every nonempty sublocale of the point
is dense, but a nonempty open need not be everything. -/
theorem em_of_coversLaw (law : CoversLaw Truth) (p : Prop) : p ∨ ¬ p := by
  have k := (law Unit (fun _ => SigmaFrameHom.id) (fun _ => ()) (fun _ => ⟨0, rfl⟩)
    ⟨⟨(), fun _ => rfl⟩, fun _ _ => ⟨(), fun _ => rfl⟩⟩).mpr (by
      intro Z _ ne U h
      refine Truth.eq_bot fun u => ne (eq_bot_of_rel ?_)
      rwa [Truth.eq_top u] at h)
  let U : Truth := p ∨ ¬ p
  obtain ⟨s, hs⟩ := k U fun e => Truth.not_of_eq_bot e
    (Or.inr fun hp => Truth.not_of_eq_bot e (Or.inl hp))
  obtain ⟨_, h⟩ := Truth.of_eq_top hs
  exact h

/-- **The classical statement is equivalent to excluded middle.** -/
theorem covers_iff_em :
    (∀ (X : Type) [SigmaFrame X], CoversLaw X) ↔ ∀ p : Prop, p ∨ ¬ p := by
  refine ⟨fun law => em_of_coversLaw (law Truth), fun em X _ ι a e onto act => ?_⟩
  have dne (p : Prop) (h : ¬ ¬ p) : p := (em p).resolve_right h
  have key (s : ℕ → ι) (U : X) (h : σSup (fun n => a (s n) U) = ⊤) :
      σSup (fun n => a (e n) U) = ⊤ := by
    refine top_unique (h.ge.trans (σSup_le _ _ fun n => ?_))
    obtain ⟨m, hm⟩ := onto (s n)
    rw [← hm]
    exact le_σSup (fun n => a (e n) U) m
  constructor
  · intro cover Z st ne U h
    refine dne _ fun hU => ne ?_
    obtain ⟨s, hs⟩ := cover U hU
    exact (covers_iff_misses act e onto U).mp (key s U hs) Z st h
  · intro dense U hU
    refine ⟨e, (covers_iff_misses act e onto U).mpr fun Z st h => dne _ fun ne => ?_⟩
    exact hU (dense Z st ne U h)

end Constructive
