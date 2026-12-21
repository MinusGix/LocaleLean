/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.LowerReals.Realization
import LocaleLean.LowerReals.Mul
import LocaleLean.SigmaFrame.Normal

/-! # Cozero elements as positive tests of bounded continuous functions

A countable join of completely-below opens determines a rational scale.
At each finite stage insert a rational threshold, and also a fresh small
positive threshold carrying the next approximation. Rounding gives the
strict cuts of a real function with values between zero and one.

Compare Picado–Pultr, Frames and Locales, XIV.6.2.1–4.
-/

namespace LocaleLean
open SigmaCompleteLattice Reals Integration
noncomputable section
variable {X : Type*} [SigmaFrame X]

namespace CozeroScale

private structure Stage (b : X) where
  dom : Finset ℚ
  cut : ℚ → X
  zero : 0 ∈ dom
  one : 1 ∈ dom
  start : cut 0 = b
  below : ∀ p ∈ dom, ∀ q ∈ dom, p < q → CompletelyBelow (cut q) (cut p)

variable {b : X}

private def first (b : X) : Stage b where
  dom := {0,1}
  cut := fun r => if r = 0 then b else ⊥
  zero := by simp
  one := by simp
  start := by simp
  below := by
    intro p hp q hq h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
      norm_num at h
    exact CompletelyBelow.bot

private def Extends (s t : Stage b) : Prop :=
  ∀ p ∈ s.dom, p ∈ t.dom ∧ t.cut p = s.cut p

private theorem insert_cut (s : Stage b) {r : ℚ} (lo : 0 < r) (hi : r < 1)
    (fresh : r ∉ s.dom) (x : X) (below : ∀ p ∈ s.dom, p < r → CompletelyBelow x (s.cut p)) :
    ∃ t : Stage b, Extends s t ∧ r ∈ t.dom ∧ x ≤ t.cut r := by
  let L := s.dom.filter fun p => p < r
  let R := s.dom.filter fun q => r < q
  have l : L.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨s.zero, lo⟩⟩
  have u : R.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨s.one, hi⟩⟩
  let i := L.max' l
  let j := R.min' u
  obtain ⟨imem, ir⟩ := Finset.mem_filter.mp (L.max'_mem l)
  obtain ⟨js, rj⟩ := Finset.mem_filter.mp (R.min'_mem u)
  have rel : CompletelyBelow (s.cut j ⊔ x) (s.cut i) := by
    have e := (s.below _ imem _ js (ir.trans rj)).sup_congr (below _ imem ir)
    rwa [sup_idem] at e
  obtain ⟨z, jz, zi⟩ := rel.interpolates
  let f (q) := if q = r then z else s.cut q
  have same (p) (hp : p ∈ s.dom) : f p = s.cut p :=
    by simp [f, show p ≠ r from fun e => fresh (e ▸ hp)]
  have order (p) (hp : p ∈ insert r s.dom) (q) (hq : q ∈ insert r s.dom) (pq : p < q) :
      CompletelyBelow (f q) (f p) := by
    rcases Finset.mem_insert.mp hp with rfl | h
    · have m := (Finset.mem_insert.mp hq).resolve_left pq.ne'
      rw [same q m, show f p = z by simp [f]]
      have le : j ≤ q := R.min'_le q (Finset.mem_filter.mpr ⟨m, pq⟩)
      have sub : s.cut q ≤ s.cut j := by
        rcases le.eq_or_lt with e | lt
        · rw [e]
        exact (s.below j js q m lt).le
      exact jz.le_of_le_left (sub.trans le_sup_left)
    rw [same p h]
    rcases Finset.mem_insert.mp hq with rfl | m
    · rw [show f q = z by simp [f]]
      have le : p ≤ i := L.le_max' p (Finset.mem_filter.mpr ⟨h, pq⟩)
      apply zi.le_of_le_right
      rcases le.eq_or_lt with e | lt
      · rw [e]
      exact (s.below p h i imem lt).le
    rw [same q m]
    exact s.below p h q m pq
  let t : Stage b := ⟨insert r s.dom, f, Finset.mem_insert_of_mem s.zero,
    Finset.mem_insert_of_mem s.one, (same _ s.zero).trans s.start, order⟩
  exact ⟨t, fun p hp => ⟨Finset.mem_insert_of_mem hp, same p hp⟩,
    Finset.mem_insert_self _ _, by simpa [t, f] using
      (le_sup_right.trans jz.le : x ≤ z)⟩

private theorem advance (s : Stage b) (q : ℚ) {x : X} (h : CompletelyBelow x b) :
    ∃ t : Stage b, Extends s t ∧ (0 < q → q < 1 → q ∈ t.dom) ∧
      ∃ r ∈ t.dom, 0 < r ∧ r < 1 ∧ x ≤ t.cut r := by
  obtain ⟨t, st, mem⟩ : ∃ t : Stage b, Extends s t ∧ (0 < q → q < 1 → q ∈ t.dom) := by
    by_cases need : 0 < q ∧ q < 1 ∧ q ∉ s.dom
    · obtain ⟨t, ext, qmem, _⟩ := insert_cut s need.1 need.2.1 need.2.2 ⊥
        fun _ _ _ => CompletelyBelow.bot
      exact ⟨t, ext, fun _ _ => qmem⟩
    exact ⟨s, fun _ hp => ⟨hp, rfl⟩, fun lo hi =>
      Classical.byContradiction fun out => need ⟨lo, hi, out⟩⟩
  let R := t.dom.filter fun p => 0 < p
  have non : R.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨t.one, zero_lt_one⟩⟩
  obtain ⟨r, pos, small⟩ := exists_between (Finset.mem_filter.mp (R.min'_mem non)).2
  have least (p) (hp : p ∈ t.dom) (ph : 0 < p) : r < p :=
    small.trans_le (R.min'_le p (Finset.mem_filter.mpr ⟨hp, ph⟩))
  have below (p) (hp : p ∈ t.dom) (pr : p < r) : CompletelyBelow x (t.cut p) := by
    rcases lt_trichotomy 0 p with lp | e | lp
    · exact (pr.asymm (least p hp lp)).elim
    · rw [← e, t.start]
      exact h
    apply h.le_of_le_right
    exact t.start.ge.trans (t.below p hp 0 t.zero lp).le
  have hi := least 1 t.one zero_lt_one
  obtain ⟨u, tu, rm, xr⟩ := insert_cut t pos hi (fun m => (least r m pos).false) x below
  refine ⟨u, ?_, fun a z => (tu q (mem a z)).1, r, rm, pos, hi, xr⟩
  intro p hp
  obtain ⟨m, e⟩ := st p hp
  exact ⟨(tu p m).1, (tu p m).2.trans e⟩

/-- An antitone rational scale with prescribed support. Every old
approximation is captured at some positive level. -/
theorem exists_scale (cz : IsCozero b) :
    ∃ s : ℚ → X, (∀ q, q < 0 → s q = ⊤) ∧ (∀ q, 1 ≤ q → s q = ⊥) ∧
      (∀ p q, p < q → CompletelyBelow (s q) (s p)) ∧ higher s 0 = b := by
  obtain ⟨x, hx, eq⟩ := cz
  obtain ⟨e, onto⟩ := exists_surjective_nat ℚ
  choose next extends' mem hit using fun n (t : Stage b) => advance t (e n) (hx n)
  let S : ℕ → Stage b := Nat.rec (first b) next
  have ext {m n : ℕ} (h : m ≤ n) : Extends (S m) (S n) := by
    intro p hp
    induction n, h using Nat.le_induction with
    | base => exact ⟨hp, rfl⟩
    | succ n _ ih =>
      obtain ⟨m', e'⟩ := extends' n (S n) p ih.1
      exact ⟨m', e'.trans ih.2⟩
  have assigned (q : ℚ) (lo : 0 < q) (hi : q < 1) : ∃ n, q ∈ (S n).dom := by
    obtain ⟨i, rfl⟩ := onto q
    exact ⟨i+1, mem i (S i) lo hi⟩
  choose! time present using assigned
  let s (q : ℚ) := if q < 0 then ⊤ else if 1 ≤ q then ⊥ else
    if q = 0 then b else (S (time q)).cut q
  have at_stage {p n} (lo : 0 ≤ p) (hi : p < 1) (hp : p ∈ (S n).dom) :
      s p = (S n).cut p := by
    unfold s
    rw [ite_eq_right lo.not_gt, ite_eq_right hi.not_ge]
    rcases lo.eq_or_lt with e | positive
    · rw [← e, ite_eq_left rfl, (S n).start]
    rw [ite_eq_right positive.ne']
    exact (ext (le_max_left (time p) n) p (present p positive hi)).2.symm.trans
      (ext (le_max_right (time p) n) p hp).2
  have has (p) (lo : 0 ≤ p) (hi : p < 1) : ∃ n, p ∈ (S n).dom := by
    rcases lo.eq_or_lt with e | pos
    · rw [← e]; exact ⟨0, (S 0).zero⟩
    exact ⟨time p, present p pos hi⟩
  have order (p q) (lt : p < q) : CompletelyBelow (s q) (s p) := by
    by_cases neg : p < 0
    · rw [show s p = ⊤ by simp [s, neg]]
      exact CompletelyBelow.self_top
    by_cases large : 1 ≤ q
    · rw [show s q = ⊥ by simp [s, large, not_lt.mpr (zero_le_one.trans large)]]
      exact CompletelyBelow.bot
    have lo := le_of_not_gt neg
    have hi := lt_of_not_ge large
    obtain ⟨i, ip⟩ := has p lo (lt.trans hi)
    obtain ⟨j, jq⟩ := has q (lo.trans lt.le) hi
    have a := (ext (le_max_left i j) p ip).1
    have c := (ext (le_max_right i j) q jq).1
    rw [at_stage lo (lt.trans hi) a, at_stage (lo.trans lt.le) hi c]
    exact (S _).below _ a _ c lt
  refine ⟨s, fun q h => by simp [s, h],
    fun q h => by simp [s, h, not_lt.mpr (zero_le_one.trans h)], order, le_antisymm ?_ ?_⟩
  · have z : s 0 = b := by simp [s]
    exact higher_le fun q pos => (order 0 q pos).le.trans_eq z
  rw [eq]
  apply σSup_le
  intro n
  obtain ⟨r, rm, pos, hi, sub⟩ := hit n (S n)
  exact sub.trans ((at_stage (n := n+1) pos.le hi rm).symm.le.trans (le_higher s pos))

/-- A cozero element is the positive cut of a continuous function with
values between zero and one. -/
theorem positive_cut (cz : IsCozero b) :
    ∃ F : NonnegFunction X, F.toLower ≤ 1 ∧ F.toLower.above 0 = b := by
  obtain ⟨s, neg, large, below, zero⟩ := exists_scale cz
  have high (q) (le : 1 ≤ q) : higher s q = ⊥ :=
    bot_unique (higher_le fun r h => (large r (le.trans h.le)).le)
  let f : LowerFunction X := {
    above := higher s
    negative := fun q h => by
      obtain ⟨r, qr, hr⟩ := exists_between h
      exact top_unique ((neg r hr).ge.trans (le_higher s qr))
    rounded := fun q => le_antisymm
      (higher_le fun r h => by
        obtain ⟨p, qp, pr⟩ := exists_between h
        exact (le_higher s pr).trans (le_higher _ qp))
      (higher_le fun r h => higher_le fun t lt => le_higher _ (h.trans lt)) }
  have bound : f ≤ (1 : LowerFunction X) := by
    intro q
    change higher s q ≤ (LowerFunction.indicator (⊤ : X)).above q
    rw [LowerFunction.indicator_above]
    split
    · exact le_top
    split
    · exact le_top
    next le => exact (high q (le_of_not_gt le)).le
  have cuts : f.SeparatedCuts := by
    intro p q lt
    obtain ⟨r, pr, rq⟩ := exists_between lt
    have sub : higher s q ≤ s q := higher_le fun t h => (below q t h).le
    exact ((below r q rq).le_of_le_left sub).le_of_le_right (le_higher s pr)
      |>.ratherBelow
  have loc : f.LocallyBounded := by
    let U (n : ℕ) : X := if n = 0 then ⊥ else ⊤
    refine ⟨U, top_unique ?_, fun n => ?_⟩
    · simpa [U] using le_σSup U 1
    rcases n with _ | n
    · simp [U]
    change higher s _ ⊓ U (n+1) = ⊥
    rw [high ((n+1 : ℕ) : ℚ) (by exact_mod_cast Nat.succ_pos n), bot_inf_eq]
  obtain ⟨F, eq⟩ := (f.exists_toLower_iff).mpr ⟨cuts, loc⟩
  exact ⟨F, eq.le.trans bound, by rw [eq]; exact zero⟩

theorem ray_above {p q : ℚ} (h : p < q) :
    CompletelyBelow (upperRay q) (upperRay p) := by
  refine ⟨fun a b => ∃ r t : ℚ, r < t ∧ a = upperRay t ∧ b = upperRay r,
    ⟨p, q, h, rfl, rfl⟩, ?_, ?_⟩
  · rintro _ _ ⟨r, t, lt, rfl, rfl⟩
    exact ⟨lowerRay t, upperRay_inf_lowerRay_of_le le_rfl, upperRay_sup_lowerRay_of_lt lt⟩
  rintro _ _ ⟨r, t, lt, rfl, rfl⟩
  obtain ⟨m, rm, mt⟩ := exists_between lt
  exact ⟨_, ⟨m, t, mt, rfl, rfl⟩, r, m, rm, rfl, rfl⟩

theorem ray_below {p q : ℚ} (h : p < q) :
    CompletelyBelow (lowerRay p) (lowerRay q) := by
  refine ⟨fun a b => ∃ r t : ℚ, r < t ∧ a = lowerRay r ∧ b = lowerRay t,
    ⟨p, q, h, rfl, rfl⟩, ?_, ?_⟩
  · rintro _ _ ⟨r, t, lt, rfl, rfl⟩
    exact ⟨upperRay r, (inf_comm _ _).trans (upperRay_inf_lowerRay_of_le le_rfl),
      (sup_comm _ _).trans (upperRay_sup_lowerRay_of_lt lt)⟩
  rintro _ _ ⟨r, t, lt, rfl, rfl⟩
  obtain ⟨m, rm, mt⟩ := exists_between lt
  exact ⟨_, ⟨r, m, rm, rfl, rfl⟩, m, t, mt, rfl, rfl⟩

private theorem interval (p q : ℚ) : IsCozero (gen p q) := by
  refine ⟨_, ?_, gen_eq_σiSup_interp p q⟩
  intro n
  split
  · dsimp only
    split
    next h =>
      change CompletelyBelow (gen _ _) (gen p q)
      rw [gen_eq_upperRay_inf_lowerRay, gen_eq_upperRay_inf_lowerRay]
      exact (ray_above h.1).inf_congr (ray_below h.2.2)
    exact CompletelyBelow.bot
  exact CompletelyBelow.bot

theorem reals (W : Reals) : IsCozero W := by
  classical
  rw [eq_σiSup_gen_le W]
  apply IsCozero.σSup
  intro n
  split
  · dsimp only
    split
    · exact interval _ _
    exact IsCozero.bot
  exact IsCozero.bot

theorem continuous (F : C X) (W : Reals) : IsCozero (F W) :=
  (reals W).map F

theorem iff_positive : IsCozero b ↔
    ∃ F : NonnegFunction X, F.toLower ≤ 1 ∧ F.toLower.above 0 = b := by
  refine ⟨positive_cut, ?_⟩
  rintro ⟨F, _, rfl⟩
  exact continuous F.toC (upperRay 0)

end CozeroScale
end
end LocaleLean
