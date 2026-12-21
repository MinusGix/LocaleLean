/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.NullSymmetry

/-! # How many marked regions select the original coin observables?

A countable family suffices. Even after fixing any finite list of
arbitrary sublocales and every outer mass there are continuum many
distinct possible families of observable opens.
-/

namespace SigmaSublocale
variable {X : Type*} [SigmaFrame X]

/-- Finitely many arbitrary sublocales can be decided simultaneously
on a nonempty closed part of any given nonempty closed part. -/
theorem finite_decisions (fit : IsFitted X) {S : Set (SigmaSublocale X)}
    (fin : S.Finite) {a : X} (proper : a ≠ ⊤) :
    ∃ u, a ≤ u ∧ u ≠ ⊤ ∧ ∀ Z ∈ S, closedSub u ≤ Z ∨ Disjoint (closedSub u) Z := by
  induction S, fin using Set.Finite.induction_on with
  | empty => exact ⟨a, le_rfl, proper, by simp⟩
  | @insert Z S _ _ ih =>
    obtain ⟨u, au, ne, h⟩ := ih
    by_cases yes : closedSub u ≤ Z
    · refine ⟨u, au, ne, ?_⟩
      rintro W (rfl | hw)
      · exact .inl yes
      exact h W hw
    rw [isFitted_le_iff fit] at yes
    push Not at yes
    obtain ⟨v, le, miss⟩ := yes
    have sub := closedSub_anti (le_sup_left : u ≤ u ⊔ v)
    refine ⟨u ⊔ v, au.trans le_sup_left, fun eq => miss ?_, ?_⟩
    · apply (openSub_isCompl_closedSub v).le_left_iff.mpr
      rw [disjoint_iff, ← closedSub_sup, closed_eq_bot_iff]
      exact eq
    rintro W (rfl | hw)
    · exact .inr ((closedSub_isCompl_openSub v).disjoint.mono (closedSub_anti le_sup_right) le)
    exact (h W hw).imp (sub.trans ·) (Disjoint.mono_left sub)

end SigmaSublocale

namespace CantorSpace.NullPieces
open LocaleLean.Integration
open SigmaSublocale SigmaValuation SigmaCompleteLattice NoAlarm Toggle
noncomputable section
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale X

/-- Every proper open stays proper after union with any translate
by a toggle sufficiently far along the stream. -/
theorem tail_overlap {u : X} (proper : u ≠ ⊤) :
    ∃ n : ℕ, ∀ m : Set ℕ, (∀ i < n, i ∉ m) → u ⊔ flip m u ≠ ⊤ := by
  by_contra! bad
  obtain ⟨C, cov, each⟩ := random_prefix_cover u
  let f := fun i => (C i).elt
  have finite (k : ℕ) : ∃ n, ∀ m : Set ℕ, (∀ i < n, i ∉ m) →
      flip m (partialSup f k) = partialSup f k := by
    induction k with
    | zero => exact ⟨0, fun m _ => by rw [partialSup_zero, (flip m).map_bot]⟩
    | succ k ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨r, hr⟩ : ∃ r, ∀ m : Set ℕ, (∀ i < r, i ∉ m) → flip m (f k) = f k := by
        rcases each k with eq | ⟨r, w, eq⟩
        · exact ⟨0, fun m _ => by unfold f; rw [eq]; exact (flip m).map_bot⟩
        exact ⟨r, fun m fix => by unfold f; rw [eq]; exact fixed_prefix m w fix⟩
      refine ⟨max n r, fun m fix => ?_⟩
      rw [partialSup_succ, (flip m).map_sup,
        hn m (fun i hi => fix i (hi.trans_le (le_max_left _ _))),
        hr m (fun i hi => fix i (hi.trans_le (le_max_right _ _)))]
  have bound (k : ℕ) : randomValuation ⊤ + randomValuation (partialSup f k) ≤
      randomValuation u + randomValuation u := by
    obtain ⟨n, hn⟩ := finite k
    obtain ⟨m, fix, full⟩ := bad n
    have le : partialSup f k ≤ u := (partialSup_le_σSup f k).trans cov.le
    have le' : partialSup f k ≤ flip m u := (hn m fix).ge.trans ((flip m).monotone le)
    have mod := randomValuation.modular u (flip m u)
    rw [full, flip_mass] at mod
    exact (add_le_add le_rfl (randomValuation.mono (le_inf le le'))).trans mod.ge
  have eq : randomValuation u = ⨆ k, randomValuation (partialSup f k) := by
    rw [← randomValuation.σcontinuous (partialSup_mono f), ← σSup_eq_σSup_partialSup, cov]
  apply proper
  apply randomValuation_faithful _ _ le_top
  refine le_antisymm (randomValuation.le_map_top _) ?_
  apply ENNReal.le_of_add_le_add_right (randomValuation.measure_ne_top u)
  conv_lhs => rw [eq, ENNReal.add_iSup]
  exact _root_.iSup_le bound

/-- The family of opens after changing the interpretation by e. -/
def family (e : Piece ≃o Piece) : Set L := Set.range (extend e ∘ openSub)

/-- All marked sublocales are decided on one nonempty closed region
of empty interior. -/
def HasPatch (S : Set L) : Prop :=
  ∃ u : X, (∀ W, u ⊓ W = ⊥ → W = ⊥) ∧ u ≠ ⊤ ∧
    ∀ Z ∈ S, closedSub u ≤ Z ∨ Disjoint (closedSub u) Z

/-- A proper bound leaves room to act, even with extra finite marks. -/
theorem hasPatch_below {A : L} (proper : A ≠ ⊤) {S : Set L} (fin : S.Finite) :
    HasPatch (Set.Iic A ∪ S) := by
  let D := part (⊤ : L)
  have ne : ¬ ⊤ ≤ D ⊔ A := fun h => proper (top_unique
    ((Random.null_iff_rare _ random_fitted randomValuation_faithful D).mp (part_null _) A h))
  rw [isFitted_le_iff random_fitted] at ne
  push Not at ne
  obtain ⟨a, ha, miss⟩ := ne
  obtain ⟨u, le, hu, decide⟩ := finite_decisions random_fitted fin
    (show a ≠ ⊤ from fun e => miss (by rw [e, openSub_top]))
  have d : D ⊔ A ≤ openSub u := ha.trans (openSub_mono le)
  refine ⟨u, fun W h => ?_, hu, fun Z hz => ?_⟩
  · have sub : D ≤ openSub u := le_sup_left.trans d
    have e : D.rel ⊥ W := sub _ _ (show ⊥ ⊓ u = W ⊓ u by rw [bot_inf_eq, inf_comm W, h])
    exact ((part_rel_bot ⊤ W).mp e).symm
  rcases hz with hz | hz
  · exact .inr ((closedSub_isCompl_openSub u).disjoint.mono_right
      ((show Z ≤ A from hz).trans (le_sup_right.trans d)))
  exact decide Z hz

theorem hasPatch_finite {S : Set L} (fin : S.Finite) : HasPatch S := by
  have ne : alarm ≠ ⊤ := fun h =>
    no_complement ⟨⊥, by rw [h]; exact isCompl_top_bot⟩
  obtain ⟨u, le, hu, decide⟩ := finite_decisions random_fitted fin ne
  exact ⟨u, fun W h => RareBlocks.dense_tail 2 W
    (bot_unique ((inf_le_inf_right W le).trans h.le)), hu, decide⟩

/-- An arbitrary prescribed pattern of late coordinates can leave the
observable family. All the marked sublocales and all masses stay fixed. -/
theorem arbitrary_tail {S : Set L} (patch : HasPatch S) :
    ∃ n : ℕ, ∀ m : Set ℕ, (∀ i < n, i ∉ m) →
      ∃ e : Piece ≃o Piece,
        (∀ Z, randomValuation.outerSub (extend e Z) = randomValuation.outerSub Z) ∧
        (∀ Z ∈ S, extend e Z = Z) ∧
        (∀ i, openSub (bit i) ∈ family e ↔ i ∉ m) := by
  obtain ⟨u, du, hu, decide⟩ := patch
  obtain ⟨n, hn⟩ := tail_overlap hu
  refine ⟨n, fun m fix => ?_⟩
  let v := u ⊔ flip m u
  have inv : flip m v = v := by unfold v; rw [(flip m).map_sup, flip_twice, sup_comm]
  have dense (W) (eq : v ⊓ W = ⊥) : W = ⊥ :=
    du W (bot_unique ((inf_le_inf_right W (show u ≤ v from le_sup_left)).trans eq.le))
  let f := switchOn m v inv
  refine ⟨restrict f, ?_⟩
  unfold family
  rw [extend_restrict]
  refine ⟨mass m v inv, fun Z hz => fixes m v inv Z ?_, fun i => ?_⟩
  · have sub : closedSub v ≤ closedSub u := closedSub_anti le_sup_left
    exact (decide Z hz).imp (sub.trans ·) (Disjoint.mono_left sub)
  refine ⟨?_, fun hi => ⟨_, fixes_bit m v inv i hi⟩⟩
  rintro ⟨W, eq⟩ hi
  change f (openSub W) = openSub (bit i) at eq
  exact moves_bit m v inv dense (hn m fix) i hi W
    ((congrArg f eq.symm).trans (twice m v inv _))

/-- Distinct *unlabeled* families. This is an injection of the power
set of ℕ into the possible families with all the markings fixed. -/
theorem continuum_families {S : Set L} (patch : HasPatch S) :
    ∃ e : Set ℕ → (Piece ≃o Piece), Function.Injective (family ∘ e) ∧
      ∀ t, (∀ Z, randomValuation.outerSub (extend (e t) Z) = randomValuation.outerSub Z) ∧
        ∀ Z ∈ S, extend (e t) Z = Z := by
  obtain ⟨n, hn⟩ := arbitrary_tail patch
  have pick (t : Set ℕ) := hn ((n + ·) '' t) (by
    rintro i hi ⟨j, _, rfl⟩
    exact hi.not_ge (Nat.le_add_right _ _))
  choose e mass fixed mem using pick
  refine ⟨e, ?_, fun t => ⟨mass t, fixed t⟩⟩
  intro s t eq
  change family (e s) = family (e t) at eq
  ext i
  have h := mem s (n + i)
  rw [eq, mem t] at h
  exact not_iff_not.mp (by simpa using h.symm)


/-- Fixing each bit fixes every open, hence every sublocale. -/
theorem bits_determine (f : L ≃o L) (fixed : ∀ i, f (openSub (bit i)) = openSub (bit i)) :
    f = OrderIso.refl _ := by
  have single (i : ℕ) (w : ℕ → Bool) :
      f (openSub (randomMap (cylinder {i} w).elt)) = openSub (randomMap (cylinder {i} w).elt) := by
    cases h : w i with
    | false =>
      have eq : randomMap (cylinder {i} w).elt = flip Set.univ (bit i) := by
        have c : IsCompl (bit i) (randomMap (cylinder {i} w).elt) := by
          apply IsCompl.of_eq
          · unfold bit
            rw [← randomMap.map_inf, ← randomMap.map_bot]
            apply congrArg randomMap
            ext x
            simp [h]
          unfold bit
          rw [← randomMap.map_sup, ← randomMap.map_top]
          apply congrArg randomMap
          ext x
          cases hx : x i <;> simp [hx, h]
        exact c.right_unique (bit_split Set.univ i (Set.mem_univ _))
      rw [eq]
      have pair := bit_split Set.univ i (Set.mem_univ _)
      have c : IsCompl (openSub (bit i)) (openSub (flip Set.univ (bit i))) :=
        IsCompl.of_eq (by rw [← openSub_inf, pair.inf_eq_bot, openSub_bot])
          (by rw [← openSub_sup, pair.sup_eq_top, openSub_top])
      have e := f.isCompl_iff.mp c
      rw [fixed] at e
      exact e.right_unique c
    | true =>
      have eq : randomMap (cylinder {i} w).elt = bit i := by
        apply congrArg randomMap
        ext x
        simp [h]
      rw [eq, fixed]
  have cyl (s : Finset ℕ) (w : ℕ → Bool) :
      f (openSub (randomMap (cylinder s w).elt)) = openSub (randomMap (cylinder s w).elt) := by
    induction s using Finset.induction_on with
    | empty =>
      have eq : (cylinder ∅ w).elt = ⊤ := by ext x; simp
      rw [eq, randomMap.map_top, openSub_top, map_top]
    | @insert i s _ ih =>
      have eq : (cylinder (insert i s) w).elt = (cylinder {i} w).elt ⊓ (cylinder s w).elt := by
        ext x
        simp
      rw [eq, randomMap.map_inf, openSub_inf, map_inf, single, ih]
  apply Observable.iso_ext random_fitted
  intro U
  obtain ⟨C, rfl, hc⟩ := random_prefix_cover U
  rw [openSub_σSup, SigmaSublocale.iSup_eq_sSup]
  change f (⨆ i, openSub (C i).elt) = ⨆ i, openSub (C i).elt
  rw [f.map_iSup]
  apply iSup_congr
  intro i
  rcases hc i with e | ⟨n, w, e⟩
  · rw [e, show (⊥ : Clopen X).elt = ⊥ from rfl, openSub_bot, f.map_bot]
  rw [e]
  exact cyl _ _

/-- Removing even one of these countably many marks loses the
distinguished family. All the other coordinate tests can stay fixed. -/
theorem bits_suffice_iff (s : Set ℕ) :
    (∀ e : Piece ≃o Piece,
      (∀ Z, randomValuation.outerSub (extend e Z) = randomValuation.outerSub Z) →
      (∀ i ∈ s, extend e (openSub (bit i)) = openSub (bit i)) →
      family e = Set.range openSub) ↔ s = Set.univ := by
  constructor
  · intro h
    apply Set.eq_univ_of_forall
    intro i
    by_contra miss
    let f := switchOn {i} _ (quiet_fixed {i})
    have eq := h (restrict f) (by rw [extend_restrict]; exact mass _ _ _)
      (by
        rw [extend_restrict]
        exact fun j hj => fixes_bit _ _ _ j (fun e => miss ((Set.mem_singleton_iff.mp e) ▸ hj)))
    have mem : f (openSub (bit i)) ∈ family (restrict f) := by
      unfold family
      rw [extend_restrict]
      exact Set.mem_range_self (bit i)
    rw [eq] at mem
    obtain ⟨v, hv⟩ := mem
    exact moves_bit _ _ (quiet_fixed {i}) (quiet_dense _) (quiet_proper _)
      i (Set.mem_singleton _) v hv.symm
  rintro rfl e _ fix
  unfold family
  rw [bits_determine _ (fun i => fix i (Set.mem_univ _))]
  rfl

end
end CantorSpace.NullPieces
