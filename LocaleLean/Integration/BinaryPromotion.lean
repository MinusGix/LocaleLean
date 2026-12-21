/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.InteriorRepresentation
import LocaleLean.Integration.Certification

/-! # A universal sequence of binary covers

In a measured observer with closed order density, a single countable
sequence of binary covers tests whether a patch can answer *every*
locally available question. The nonzero successful patches are precisely
the observable atoms of the event algebra. No countable basis is needed.
-/

open scoped ENNReal
namespace LocaleLean.Integration.Certification
open SigmaCompleteLattice SigmaValuation Conditioning
noncomputable section
universe u v

variable {B : Type u} [SigmaFrame B] {ν : SigmaValuation B} [IsFiniteValuation ν]
  (faith : Random.IsFaithful ν) (bool : ComplementedLattice B)

/-- Either an atom is present or there is an arbitrarily small nonzero
subevent. A positive lower bound on the size of all pieces would make
arbitrarily long sequences of proper splittings impossible. -/
theorem small_or_atom (ν : SigmaValuation B) [IsFiniteValuation ν]
    (bool : ComplementedLattice B) {E : B} (ne : E ≠ ⊥) {ε : ℝ} (pos : 0 < ε) :
    ∃ D, D ≤ E ∧ D ≠ ⊥ ∧ (IsAtom D ∨ (ν D).toReal ≤ ε) := by
  by_contra! bad
  have bound (n : ℕ) (D : B) (le : D ≤ E) (nz : D ≠ ⊥) :
      (n : ℝ) * ε ≤ (ν D).toReal := by
    induction n generalizing D with
    | zero => simp
    | succ n ih =>
      obtain ⟨P, lt, p⟩ : ∃ P, P < D ∧ P ≠ ⊥ := by
        by_contra! atom
        exact (bad D le nz).1 ⟨nz, atom⟩
      obtain ⟨C, c⟩ := bool.exists_isCompl P
      have q : D ⊓ C ≠ ⊥ := fun eq =>
        lt.not_ge (c.le_left_iff.mpr (disjoint_iff.mpr eq))
      have full : P ⊔ D ⊓ C = D := by
        rw [inf_comm, sup_inf_left, c.sup_eq_top, top_inf_eq, sup_eq_right.mpr lt.le]
      have e := ν.map_sup_of_Disjoint (c.disjoint.mono_right
        (show D ⊓ C ≤ C from inf_le_right))
      rw [full] at e
      rw [e, ENNReal.toReal_add (ν.measure_ne_top _) (ν.measure_ne_top _),
        Nat.cast_succ, add_mul, one_mul]
      exact add_le_add (ih P (lt.le.trans le) p)
        (bad _ (inf_le_left.trans le) q).2.le
  obtain ⟨n, large⟩ := exists_nat_gt ((ν E).toReal / ε)
  exact (bound n E le_rfl ne).not_gt ((div_lt_iff₀ pos).mp large)

include faith bool in
/-- Countably many such pieces cover the event algebra. -/
theorem cover_small_or_atoms {ε : ℝ} (pos : 0 < ε) :
    ∃ D : ℕ → B, σSup D = ⊤ ∧ ∀ n, IsAtom (D n) ∨ (ν (D n)).toReal ≤ ε := by
  obtain ⟨D, ok, max⟩ := countable_join faith {A | IsAtom A ∨ (ν A).toReal ≤ ε}
  refine ⟨D, ?_, fun n => ?_⟩
  · obtain ⟨E, c⟩ := bool.exists_isCompl (σSup D)
    by_cases ne : E = ⊥
    · simpa [ne] using c.sup_eq_top
    obtain ⟨F, le, non, part⟩ := small_or_atom ν bool ne pos
    exact (non (bot_unique ((le_inf (max F part) le).trans c.inf_eq_bot.le))).elim
  rcases ok n with h | e
  · exact h
  exact .inr (by rw [e, ν.map_bot, ENNReal.toReal_zero]; exact pos.le)

theorem hits_cover {W : B} (nz : W ≠ ⊥) {D : ℕ → B} (cov : σSup D = ⊤) :
    ∃ i, ¬ Disjoint W (D i) := by
  by_contra! h
  apply nz
  rw [← inf_top_eq W, ← cov, SigmaFrame.inf_σSup_eq]
  exact bot_unique (σSup_le _ _ fun i => (h i).le_bot)

include faith bool in
theorem countable_atom_test :
    ∃ D : ℕ → B, ∀ W : B,
      (∀ i, W ≤ D i ∨ Disjoint W (D i)) ↔ W = ⊥ ∨ IsAtom W := by
  choose E cov ok using fun n : ℕ => cover_small_or_atoms faith bool
    (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨fun i => E i.unpair.1 i.unpair.2, fun W => ⟨fun cert => ?_, ?_⟩⟩
  · by_cases w : W = ⊥
    · exact .inl w
    have pos : 0 < (ν W).toReal := ENNReal.toReal_pos
      (fun e => w (faith ⊥ W bot_le (ν.map_bot.trans e.symm)).symm) (ν.measure_ne_top _)
    obtain ⟨n, lt⟩ := exists_nat_one_div_lt pos
    obtain ⟨i, meets⟩ := hits_cover w (cov n)
    have le : W ≤ E n i := by
      have test := cert (Nat.pair n i)
      simp only [Nat.unpair_pair] at test
      exact test.resolve_right meets
    rcases ok n i with atom | small
    · exact .inr (((atom.le_iff.mp le).resolve_left w).symm ▸ atom)
    exact (lt.not_ge ((ENNReal.toReal_mono (ν.measure_ne_top _) (ν.mono le)).trans small)).elim
  rintro (rfl | atom) i
  · exact .inl bot_le
  rcases atom.le_iff.mp (inf_le_left (a := W) (b := E i.unpair.1 i.unpair.2)) with d | e
  · exact .inr (disjoint_iff.mpr d)
  exact .inl (e.ge.trans inf_le_right)

variable {X : Type v} [SigmaFrame X] (j : X →σ B)

/-- Exact closed representatives, supplied in particular by the
interior representation theorem for measured observers. -/
def ClosedExhaustion : Prop :=
  ∀ E : B, ∃ (U : ℕ → X) (F : ℕ → B),
    (∀ n, IsCompl (j (U n)) (F n)) ∧ σSup F = E

private theorem disjoint_join {E W : B} {F : ℕ → B} (cov : σSup F = E)
    (d : ∀ i, Disjoint W (F i)) : Disjoint W E := by
  rw [disjoint_iff, ← cov, SigmaFrame.inf_σSup_eq]
  exact bot_unique (σSup_le _ _ fun i => (d i).le_bot)

theorem atom_selects {D : B} (atom : D = ⊥ ∨ IsAtom D)
    {f : ℕ → B} (cov : σSup f = ⊤) : ∃ i, D ≤ f i := by
  rcases atom with rfl | h
  · exact ⟨0, bot_le⟩
  obtain ⟨i, hit⟩ := hits_cover h.1 cov
  have e := (h.le_iff.mp (show D ⊓ f i ≤ D from inf_le_left)).resolve_left
    (fun eq => hit (disjoint_iff.mpr eq))
  exact ⟨i, e.ge.trans inf_le_right⟩

theorem atom_binary {D A C : B} (atom : D = ⊥ ∨ IsAtom D) (cov : A ⊔ C = ⊤) :
    D ≤ A ∨ D ≤ C := by
  rw [sup_eq_σSup] at cov
  obtain ⟨_ | i, le⟩ := atom_selects atom cov
  · exact .inl le
  exact .inr le

variable (inj : Function.Injective j) (closed : ClosedExhaustion j)

include inj in
private theorem reflect_le {U V : X} (le : j U ≤ j V) : U ≤ V :=
  inf_eq_left.mp (inj (by rw [j.map_inf, inf_eq_left.mpr le]))

include closed inj bool in
/-- Binary old covers encode the decision of one arbitrary event
without assuming that either answer to that decision is observable. -/
theorem encode_event (E : B) :
    ∃ U V : ℕ → X, (∀ k, U k ⊔ V k = ⊤) ∧ ∀ W : B,
      (∀ k, W ≤ j (U k) ∨ W ≤ j (V k)) ↔ W ≤ E ∨ Disjoint W E := by
  obtain ⟨N, c⟩ := bool.exists_isCompl E
  obtain ⟨U, F, u, ef⟩ := closed E
  obtain ⟨V, G, v, eg⟩ := closed N
  have fe (i) : F i ≤ E := (le_σSup F i).trans ef.le
  have gn (i) : G i ≤ N := (le_σSup G i).trans eg.le
  refine ⟨fun k => U k.unpair.1, fun k => V k.unpair.2, fun k => ?_, fun W => ?_⟩
  · apply inj
    rw [j.map_sup, j.map_top]
    have sub := (v k.unpair.2).le_left_iff.mpr (c.disjoint.mono (fe k.unpair.1)
      (gn k.unpair.2))
    exact top_unique ((u k.unpair.1).sup_eq_top.ge.trans (sup_le_sup_left sub _))
  constructor
  · intro answers
    by_cases avoid : Disjoint W E
    · exact .inr avoid
    obtain ⟨i, hit⟩ : ∃ i, ¬ Disjoint W (F i) := by
      by_contra! d
      exact avoid (disjoint_join ef d)
    left
    apply c.le_left_iff.mpr
    apply disjoint_join eg
    intro m
    have split := answers (Nat.pair i m)
    simp only [Nat.unpair_pair] at split
    exact (v m).le_left_iff.mp (split.resolve_left fun le => hit ((u i).le_left_iff.mp le))
  rintro (yes | no) k
  · exact .inr ((v _).le_left_iff.mpr (c.disjoint.mono yes (gn _)))
  exact .inl ((u _).le_left_iff.mpr (no.mono_right (fe _)))

include faith closed inj bool in
/-- One sequence suffices to test *all* binary covers on every
patch, including patches not currently observable. -/
theorem universal_binary :
    ∃ U V : ℕ → X, (∀ k, U k ⊔ V k = ⊤) ∧ ∀ W : B,
      (∀ k, W ≤ j (U k) ∨ W ≤ j (V k)) ↔ W = ⊥ ∨ IsAtom W := by
  obtain ⟨D, test⟩ := countable_atom_test faith bool
  choose U V cov ok using fun i => encode_event bool j inj closed (D i)
  refine ⟨fun k => U k.unpair.1 k.unpair.2, fun k => V k.unpair.1 k.unpair.2,
    fun k => cov _ _, fun W => ?_⟩
  rw [← test W]
  constructor
  · intro h i
    exact (ok i W).mp fun n => by simpa only [Nat.unpair_pair] using h (Nat.pair i n)
  exact fun h k => (ok _ W).mpr (h k.unpair.1) k.unpair.2

/-- Promotion for countably many binary open covers. -/
def BinaryPromotion (X : Type*) [SigmaFrame X] : Prop :=
  ∀ U V : ℕ → X, (∀ k, U k ⊔ V k = ⊤) →
    Common (fun k W => W ≤ U k ∨ W ≤ V k)

/-- A countable cover by open ambient atoms. Empty patches are allowed. -/
def OpenAtoms : Prop := Common (fun _ : Unit => fun W => j W = ⊥ ∨ IsAtom (j W))

include inj in
theorem openAtoms_binary (h : OpenAtoms j) : BinaryPromotion X := by
  obtain ⟨W, cov, atom⟩ := h
  intro U V full
  refine ⟨W, cov, fun i k => ?_⟩
  have top : j (U k) ⊔ j (V k) = ⊤ := by rw [← j.map_sup, full, j.map_top]
  exact (atom_binary (atom i ()) top).imp (reflect_le j inj) (reflect_le j inj)

include faith closed inj bool in
theorem binary_iff : BinaryPromotion X ↔ OpenAtoms j := by
  refine ⟨fun h => ?_, openAtoms_binary j inj⟩
  obtain ⟨U, V, cov, test⟩ := universal_binary faith bool j inj closed
  obtain ⟨W, full, good⟩ := h U V cov
  exact ⟨W, full, fun i _ => (test _).mp fun k =>
    (good i k).imp (fun le => j.monotone le) (fun le => j.monotone le)⟩

include inj in
/-- The same cover works for every question in any family, of any
cardinality, if each question has some countable answering cover. -/
theorem openAtoms_common (h : OpenAtoms j) {Q : Type*} (P : Q → X → Prop)
    (down : ∀ q U V, U ≤ V → P q V → P q U)
    (available : ∀ q, ∃ W : ℕ → X, σSup W = ⊤ ∧ ∀ i, P q (W i)) : Common P := by
  obtain ⟨W, cov, atom⟩ := h
  refine ⟨W, cov, fun i q => ?_⟩
  obtain ⟨V, top, p⟩ := available q
  have full : σSup (fun k => j (V k)) = ⊤ := by rw [← j.map_σSup, top, j.map_top]
  obtain ⟨k, le⟩ := atom_selects (atom i ()) full
  exact down q _ _ (reflect_le j inj le) (p k)

theorem openAtoms_onto (h : OpenAtoms j) : Function.Surjective j := by
  classical
  obtain ⟨W, cov, atom⟩ := h
  intro E
  let f := fun i => if j (W i) ≤ E then W i else ⊥
  refine ⟨σSup f, ?_⟩
  rw [j.map_σSup]
  refine le_antisymm (σSup_le _ _ ?_) ?_
  · intro i
    dsimp [f]
    split
    · assumption
    rw [j.map_bot]; exact bot_le
  have full : σSup (fun i => j (W i)) = ⊤ := by rw [← j.map_σSup, cov, j.map_top]
  rw [← inf_top_eq E, ← full, SigmaFrame.inf_σSup_eq]
  apply σSup_le
  intro i
  refine le_trans ?_ (le_σSup (fun n => j (f n)) i)
  dsimp only [f]
  split
  · exact inf_le_right
  next bad =>
    rcases atom i () with e | a
    · exact (bad (e.le.trans bot_le)).elim
    have z := (a.le_iff.mp (show E ⊓ j (W i) ≤ j (W i) from inf_le_right)).resolve_right
      fun eq => bad (eq.ge.trans inf_le_left)
    exact z.le.trans bot_le

include faith bool in
theorem interior_binary_iff (I : ObservationInterior B) (dense : I.ClosedDense) :
    BinaryPromotion I.Reports ↔ OpenAtoms I.incl := by
  apply binary_iff faith bool I.incl (fun _ _ e => Subtype.ext e)
  intro E
  obtain ⟨U, F, c, cov⟩ := (I.closedDense_iff faith bool).mp dense E
  exact ⟨fun n => ⟨U n, (c n).1⟩, F, fun n => (c n).2, cov⟩

section Measured
variable {Y : Type u} [SigmaFrame Y] {μ : SigmaValuation Y} [IsFiniteValuation μ]
  (fit : SigmaSublocale.IsFitted Y) (hμ : Random.IsFaithful μ)

include fit hμ in
theorem measured_binary_iff :
    BinaryPromotion Y ↔ OpenAtoms (embed μ fit) :=
  binary_iff (faithful μ fit) (hull_boolean fit) (embed μ fit)
    (injective_of_faithful μ fit hμ)
    ((hull_covers fit).normal_form (faithful μ fit) (complemented μ fit))

include fit hμ in
theorem binary_common (h : BinaryPromotion Y) {Q : Type*} (P : Q → Y → Prop)
    (down : ∀ q U V, U ≤ V → P q V → P q U)
    (available : ∀ q, ∃ W : ℕ → Y, σSup W = ⊤ ∧ ∀ i, P q (W i)) : Common P :=
  openAtoms_common (embed μ fit) (injective_of_faithful μ fit hμ)
    ((measured_binary_iff fit hμ).mp h) P down available

end Measured
end
end LocaleLean.Integration.Certification
