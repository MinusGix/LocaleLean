/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Congruence.Dense
import LocaleLean.SigmaFrameHom
import Mathlib.Data.Set.Countable

/-! # Countable subcovers by arbitrary σ-sublocales

On a countably based σ-frame the clear congruences of principal ideals
generate all sublocales by joins and have the countable subcover property.
See Manuell, *A special class of congruences on κ-frames*, Lemma 3.3
and Theorem 3.7 for the clear congruence formula and general generation
theorem (with the congruence order reversed).
-/

open SigmaCompleteLattice

/-- A cover here is a join in the given lattice. No frame law is assumed. -/
def Order.HasCountableSubcover {L : Type*} [CompleteLattice L] (k : L) : Prop :=
  ∀ S : Set L, k ≤ sSup S → ∃ T ⊆ S, T.Countable ∧ k ≤ sSup T

/-- A countable join basis. Every failed inequality is detected from below. -/
def SigmaFrame.HasCountableBasis (X : Type*) [SigmaFrame X] : Prop :=
  ∃ b : ℕ → X, ∀ a u : X, (∀ i, b i ≤ a → b i ≤ u) → a ≤ u

/-- Every σ-ideal of opens is principal. This form of the countable
subcover property avoids choosing a complete lattice instance on X. -/
def SigmaFrame.HasPrincipalIdeals (X : Type*) [SigmaFrame X] : Prop :=
  ∀ I : SigmaIdeal X, ∃ u : X, u ∈ I ∧ ∀ x ∈ I, x ≤ u

namespace SigmaSublocale
variable {X : Type*} [SigmaFrame X]

/-- The smallest dense part of the closed complement of u lies in Y
exactly when u is the largest open in its Y-equivalence class. -/
theorem clear_principal_le_iff (u : X) (Y : SigmaSublocale X) :
    clearCongr (SigmaIdeal.principal u) ≤ Y ↔ ∀ a, Y.rel u (u ⊔ a) → a ≤ u := by
  constructor
  · intro h a ha
    have w := (h _ _ ha ⊤).mp (show u ⊓ ⊤ ≤ u from inf_le_left)
    exact le_sup_right.trans (by simpa only [SigmaIdeal.mem_principal, inf_top_eq] using w)
  intro h
  have step {a b : X} (hab : Y.rel a b) (ha : a ≤ u) : b ≤ u := by
    apply h
    simpa only [sup_eq_left.mpr ha] using Y.sup_congr (Y.refl u) hab
  intro a b hab x
  have e := Y.inf_congr hab (Y.refl x)
  exact ⟨step e, step (Y.symm e)⟩

/-- Restrict a cover to the closed complement of u. For each basic open
surviving there, retain one witness that it still survives. -/
theorem clear_principal_countable (basis : SigmaFrame.HasCountableBasis X) (u : X) :
    Order.HasCountableSubcover (clearCongr (SigmaIdeal.principal u)) := by
  classical
  obtain ⟨b, hb⟩ := basis
  intro S h
  let J := {i : ℕ // ¬ b i ≤ u}
  have witness (i : J) : ∃ Y ∈ S, ¬ Y.rel u (u ⊔ b i) := by
    by_contra! bad
    exact i.property ((clear_principal_le_iff u _).mp h _ bad)
  choose Y mem miss using witness
  refine ⟨Set.range Y, Set.range_subset_iff.mpr mem, Set.countable_range _, ?_⟩
  apply (clear_principal_le_iff u _).mpr
  intro a ha
  apply hb
  intro i hi
  by_contra hn
  let j : J := ⟨i, hn⟩
  have e := (Y j).inf_congr (ha (Y j) (Set.mem_range_self j)) ((Y j).refl (u ⊔ b i))
  apply miss j
  simpa only [inf_eq_left.mpr (le_sup_left : u ≤ u ⊔ b i),
    inf_eq_right.mpr (sup_le_sup_left hi u)] using e

/-- Every congruence class has a greatest representative. Only a
countable join is taken in X. -/
theorem exists_greatest_rep (basis : SigmaFrame.HasCountableBasis X)
    (Y : SigmaSublocale X) (a : X) :
    ∃ u, Y.rel a u ∧ ∀ x, Y.rel a (a ⊔ x) → x ≤ u := by
  classical
  obtain ⟨b, hb⟩ := basis
  let f (i : ℕ) := if Y.rel a (a ⊔ b i) then a ⊔ b i else a
  have hf (i) : Y.rel a (f i) := by
    unfold f
    split
    · assumption
    exact Y.refl _
  refine ⟨σSup f, ?_, fun x hx => hb _ _ fun i hi => ?_⟩
  · simpa only [σSup_const] using Y.σSup_congr (f := fun _ => a) hf
  have he : Y.rel a (a ⊔ b i) := by
    simpa only [inf_eq_left.mpr (le_sup_left : a ≤ a ⊔ b i),
      inf_eq_right.mpr (sup_le_sup_left hi a)] using Y.inf_congr hx (Y.refl (a ⊔ b i))
  exact le_trans (by simp [f, he]) (le_σSup f i)

/-- A countable join basis makes every σ-ideal principal. -/
theorem _root_.SigmaFrame.HasCountableBasis.principalIdeals
    (basis : SigmaFrame.HasCountableBasis X) :
    SigmaFrame.HasPrincipalIdeals X := by
  intro I
  obtain ⟨u, h, greatest⟩ := exists_greatest_rep basis (clearCongr I) ⊥
  simp only [bot_sup_eq, clearCongr_rel_bot] at h greatest
  exact ⟨u, h, greatest⟩

/-- The opens whose join with a leaves its class unchanged form a σ-ideal. -/
def belowClass (Y : SigmaSublocale X) (a : X) : SigmaIdeal X where
  carrier := {x | Y.rel a (a ⊔ x)}
  bot_mem := by simp [Y.refl]
  down_closed := by
    intro x y le h
    change Y.rel a (a ⊔ y) at h
    change Y.rel a (a ⊔ x)
    simpa only [inf_eq_left.mpr (le_sup_left : a ≤ a ⊔ x),
      inf_eq_right.mpr (sup_le_sup_left le a)] using Y.inf_congr h (Y.refl (a ⊔ x))
  σSup_mem := by
    intro f hf
    change Y.rel a (a ⊔ σSup f)
    rw [sup_σSup_eq]
    simpa only [σSup_const] using
      Y.σSup_congr (f := fun _ => a) (g := fun i => a ⊔ f i) hf

/-- Greatest representatives without a countable basis. -/
theorem greatest_rep (principal : SigmaFrame.HasPrincipalIdeals X)
    (Y : SigmaSublocale X) (a : X) :
    ∃ u, Y.rel a u ∧ ∀ x, Y.rel a (a ⊔ x) ↔ x ≤ u := by
  obtain ⟨u, hu, h⟩ := principal (belowClass Y a)
  have au := h a (show Y.rel a (a ⊔ a) by rw [sup_idem]; exact Y.refl _)
  refine ⟨u, ?_, fun x => ⟨h x, fun le => (belowClass Y a).down_closed le hu⟩⟩
  change Y.rel a (a ⊔ u) at hu
  rwa [sup_eq_right.mpr au] at hu

/-- Principal clear pieces suffice to test every inclusion whenever
the σ-ideals of opens are principal. -/
theorem le_of_clear_le (principal : SigmaFrame.HasPrincipalIdeals X)
    {Y Z : SigmaSublocale X}
    (h : ∀ u, clearCongr (SigmaIdeal.principal u) ≤ Y →
      clearCongr (SigmaIdeal.principal u) ≤ Z) : Y ≤ Z := by
  have step (a b : X) (hab : Z.rel a b) : Y.rel a (a ⊔ b) := by
    obtain ⟨u, ha, maxu⟩ := greatest_rep principal Y a
    have le : clearCongr (SigmaIdeal.principal u) ≤ Y := by
      apply (clear_principal_le_iff u _).mpr
      exact fun x hx => (maxu x).mp (Y.trans (Y.trans ha hx) (Y.sup_congr (Y.symm ha) (Y.refl x)))
    have au := (maxu a).mp (by rw [sup_idem]; exact Y.refl _)
    have bu : b ≤ u := by
      apply (clear_principal_le_iff u Z).mp (h u le)
      simpa only [sup_eq_left.mpr au] using Z.sup_congr (Z.refl u) hab
    exact Y.trans ha (Y.symm (by simpa only [sup_eq_left.mpr bu] using Y.sup_congr ha (Y.refl b)))
  intro a b hab
  exact Y.trans (step a b hab) (Y.symm (by rw [sup_comm]; exact step b a (Z.symm hab)))

theorem le_of_clear_principal_le (basis : SigmaFrame.HasCountableBasis X)
    {Y Z : SigmaSublocale X}
    (h : ∀ u, clearCongr (SigmaIdeal.principal u) ≤ Y →
      clearCongr (SigmaIdeal.principal u) ≤ Z) : Y ≤ Z :=
  le_of_clear_le basis.principalIdeals h

/-- The sublocales admitting countable subcovers are exactly the
countable joins of principal clear pieces, allowing the empty join. -/
theorem hasCountableSubcover_iff_of_clear (principal : SigmaFrame.HasPrincipalIdeals X)
    (ctClear : ∀ u : X, Order.HasCountableSubcover (clearCongr (SigmaIdeal.principal u)))
    (Y : SigmaSublocale X) :
    Order.HasCountableSubcover Y ↔ ∃ T : Set (SigmaSublocale X), T.Countable ∧
      (∀ Z ∈ T, ∃ u, Z = clearCongr (SigmaIdeal.principal u)) ∧ Y = sSup T := by
  classical
  constructor
  · intro h
    let S := {Z : SigmaSublocale X | Z ≤ Y ∧ ∃ u, Z = clearCongr (SigmaIdeal.principal u)}
    have cov : Y ≤ sSup S :=
      le_of_clear_le principal fun u hu => le_sSup ⟨hu, u, rfl⟩
    obtain ⟨T, sub, ct, le⟩ := h S cov
    exact ⟨T, ct, fun _ hz => (sub hz).2, le_antisymm le (sSup_le fun _ hz => (sub hz).1)⟩
  rintro ⟨T, ct, ht, rfl⟩ S h
  have pick (Z : T) : ∃ R ⊆ S, R.Countable ∧ Z.val ≤ sSup R := by
    obtain ⟨u, eq⟩ := ht Z Z.property
    have le := (le_sSup Z.property).trans h
    rw [eq] at le ⊢
    exact ctClear u S le
  choose R sub count cov using pick
  have : Countable T := ct.to_subtype
  refine ⟨⋃ z, R z, Set.iUnion_subset sub, Set.countable_iUnion count, sSup_le fun Z hz => ?_⟩
  exact (cov ⟨Z, hz⟩).trans (sSup_le_sSup (Set.subset_iUnion R _))

theorem hasCountableSubcover_iff (basis : SigmaFrame.HasCountableBasis X)
    (Y : SigmaSublocale X) :
    Order.HasCountableSubcover Y ↔ ∃ T : Set (SigmaSublocale X), T.Countable ∧
      (∀ Z ∈ T, ∃ u, Z = clearCongr (SigmaIdeal.principal u)) ∧ Y = sSup T :=
  hasCountableSubcover_iff_of_clear basis.principalIdeals (clear_principal_countable basis) Y

end SigmaSublocale

/-- A countable join basis descends through any surjective σ-frame homomorphism. -/
theorem SigmaFrame.HasCountableBasis.image {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
    (b : SigmaFrame.HasCountableBasis X) (f : X →σ Y) (onto : Function.Surjective f) :
    SigmaFrame.HasCountableBasis Y := by
  have principal := b.principalIdeals
  obtain ⟨d, hd⟩ := b
  refine ⟨f ∘ d, fun v w h => ?_⟩
  obtain ⟨u, rfl⟩ := onto v
  let I : SigmaIdeal X := {
    carrier := {x | f x ≤ w}
    bot_mem := by simp
    down_closed := fun _ _ le h => (f.monotone le).trans h
    σSup_mem := by
      intro g hg
      change f (σSup g) ≤ w
      rw [f.map_σSup]
      exact σSup_le _ _ hg }
  obtain ⟨a, ha, max⟩ := principal I
  exact (f.monotone (hd _ _ fun i hi => max _ (h i (f.monotone hi)))).trans ha
