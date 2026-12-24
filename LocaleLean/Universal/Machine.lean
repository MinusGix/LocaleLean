/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Universal.Budget
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.List

/-! # Monotone machines and a universal one

A monotone machine reads a tape of coin flips and prints bits. It is given by a computable function
`F`, where `F w i` is the bit printed at place `i` once the part `w` of the tape has been read, or
`none` if that bit has not been printed yet. Reading more of the tape never changes a printed bit.

`run c` makes a monotone machine out of any program `c`, and every monotone machine is obtained in
this way (`exists_run`). The machine `universal` reads a number `c`, written as `c` ones and a zero,
and then behaves like `run c`.
-/

open Encodable Denumerable
open Nat.Partrec (Code)

namespace Universal

/-- A monotone machine. -/
structure IsMachine (F : List Bool → ℕ → Option Bool) : Prop where
  computable : Computable₂ F
  mono {w v : List Bool} {i : ℕ} {b : Bool} : F w i = some b → F (w ++ v) i = some b

theorem IsMachine.mono_pre {F : List Bool → ℕ → Option Bool} (hF : IsMachine F) {τ : ℕ → Bool}
    {m n i : ℕ} {b : Bool} (h : m ≤ n) (k : F (pre τ m) i = some b) : F (pre τ n) i = some b := by
  rw [← List.take_append_drop m (pre τ n), take_pre τ h]
  exact hF.mono k

open Classical in
/-- What the machine prints at place `i` on the infinite tape `τ`, or `none` if it never prints
that bit. -/
noncomputable def out (F : List Bool → ℕ → Option Bool) (τ : ℕ → Bool) (i : ℕ) : Option Bool :=
  if h : ∃ n, (F (pre τ n) i).isSome then F (pre τ (Nat.find h)) i else none

theorem out_eq_some {F : List Bool → ℕ → Option Bool} (hF : IsMachine F) {τ : ℕ → Bool} {i : ℕ}
    {b : Bool} : out F τ i = some b ↔ ∃ n, F (pre τ n) i = some b := by
  classical
  constructor
  · intro h
    unfold out at h
    split_ifs at h with k
    exact ⟨_, h⟩
  · rintro ⟨n, h⟩
    have k : ∃ n, (F (pre τ n) i).isSome := ⟨n, by simp [h]⟩
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (Nat.find_spec k)
    have e := hF.mono_pre (le_max_left (Nat.find k) n) hc
    rw [hF.mono_pre (le_max_right (Nat.find k) n) h] at e
    rw [out, dite_eq_left k, hc, e]

/-- Two machines that print the same bits have the same output. -/
theorem out_congr {F G : List Bool → ℕ → Option Bool} (hF : IsMachine F) (hG : IsMachine G)
    {τ σ : ℕ → Bool} (h : ∀ i b, (∃ n, F (pre τ n) i = some b) ↔ ∃ n, G (pre σ n) i = some b) :
    out F τ = out G σ := by
  funext i
  refine Option.ext fun b => ?_
  rw [out_eq_some hF, out_eq_some hG]
  exact h i b

/-! ### Machines from programs -/

/-- One attempt: `m` codes a number of steps and a length of tape. -/
def attempt (c : Code) (w : List Bool) (i m : ℕ) : Option Bool :=
  (Code.evaln m.unpair.1 c (encode (w.take m.unpair.2, i))).bind fun n =>
    (decode (α := Option Bool) n).getD none

/-- The first successful attempt among those that need no more tape than `w`. -/
def run (c : Code) (w : List Bool) (i : ℕ) : Option Bool :=
  ((List.range (w.length + 1)).filterMap (attempt c w i)).head?

theorem primrec_attempt :
    Primrec₂ fun (a : Code × List Bool × ℕ) (m : ℕ) => attempt a.1 a.2.1 a.2.2 m := by
  refine Primrec.option_bind (f := fun a : (Code × List Bool × ℕ) × ℕ =>
    Code.evaln a.2.unpair.1 a.1.1 (encode (a.1.2.1.take a.2.unpair.2, a.1.2.2))) ?_ ?_
  · refine Code.primrec_evaln.comp (.pair (.pair ?_ ?_) ?_)
    · exact Primrec.fst.comp (Primrec.unpair.comp .snd)
    · exact Primrec.fst.comp .fst
    · refine Primrec.encode.comp (.pair ?_ ?_)
      · exact Primrec.list_take.comp (Primrec.snd.comp (Primrec.unpair.comp .snd))
          (Primrec.fst.comp (Primrec.snd.comp .fst))
      · exact Primrec.snd.comp (Primrec.snd.comp .fst)
  · exact Primrec.option_getD.comp (Primrec.decode.comp .snd) (.const none)

theorem primrec_run : Primrec fun a : Code × List Bool × ℕ => run a.1 a.2.1 a.2.2 :=
  Primrec.list_head?.comp (Primrec.listFilterMap
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp
      (Primrec.fst.comp .snd)))) primrec_attempt)

theorem attempt_append {c : Code} {w v : List Bool} {i m : ℕ} (h : m ≤ w.length) :
    attempt c (w ++ v) i m = attempt c w i m := by
  rw [attempt, attempt, List.take_append_of_le_length ((Nat.unpair_right_le m).trans h)]

theorem run_mono {c : Code} {w v : List Bool} {i : ℕ} {b : Bool} (h : run c w i = some b) :
    run c (w ++ v) i = some b := by
  have e : (List.range ((w ++ v).length + 1)).filterMap (attempt c (w ++ v) i) =
      (List.range (w.length + 1)).filterMap (attempt c w i) ++
        ((List.range v.length).map (w.length + 1 + ·)).filterMap (attempt c (w ++ v) i) := by
    rw [List.length_append, show w.length + v.length + 1 = w.length + 1 + v.length by omega,
      List.range_add, List.filterMap_append]
    congr 1
    exact List.filterMap_congr fun m hm =>
      attempt_append (Nat.lt_succ_iff.mp (List.mem_range.mp hm))
  unfold run at h ⊢
  rw [e, List.head?_append, h]
  rfl

theorem isMachine_run (c : Code) : IsMachine (run c) where
  computable := (primrec_run.comp (.pair (.const c) .id)).to_comp
  mono := run_mono

/-- A program that computes the function `F` of a monotone machine behaves like that machine. -/
theorem out_run {F : List Bool → ℕ → Option Bool} (hF : IsMachine F) {c : Code}
    (ev : ∀ w i, Code.eval c (encode (w, i)) = Part.some (encode (F w i))) :
    out (run c) = out F := by
  have sound {w : List Bool} {i m : ℕ} {b : Bool} (h : attempt c w i m = some b) :
      F (w.take m.unpair.2) i = some b := by
    obtain ⟨n, hn, k⟩ := Option.bind_eq_some_iff.mp h
    have := Code.evaln_sound (Option.mem_def.mpr hn)
    rw [ev, Part.mem_some_iff] at this
    subst this
    simpa using k
  refine funext fun τ => out_congr (isMachine_run c) hF fun i b => ⟨?_, ?_⟩
  · rintro ⟨n, h⟩
    obtain ⟨m, -, k⟩ := List.mem_filterMap.mp (List.mem_of_head? h)
    refine ⟨n, ?_⟩
    rw [← List.take_append_drop m.unpair.2 (pre τ n)]
    exact hF.mono (sound k)
  · rintro ⟨n, h⟩
    obtain ⟨s, hs⟩ := Code.evaln_complete.mp
      (show encode (F (pre τ n) i) ∈ Code.eval c (encode (pre τ n, i)) by rw [ev]; simp)
    let m := Nat.pair s n
    have at_m : attempt c (pre τ m) i m = some b := by
      rw [attempt, Nat.unpair_pair, take_pre τ (Nat.right_le_pair s n), Option.mem_def.mp hs, h]
      simp
    have mem : b ∈ (List.range ((pre τ m).length + 1)).filterMap (attempt c (pre τ m) i) :=
      List.mem_filterMap.mpr ⟨m, by simp, at_m⟩
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp
      (List.isSome_head?.mpr (List.ne_nil_of_mem mem))
    obtain ⟨m', -, k⟩ := List.mem_filterMap.mp (List.mem_of_head? hd)
    have e1 : F (pre τ m) i = some d := by
      rw [← List.take_append_drop m'.unpair.2 (pre τ m)]
      exact hF.mono (sound k)
    rw [hF.mono_pre (Nat.right_le_pair s n) h] at e1
    exact ⟨m, hd.trans e1.symm⟩

/-- **Every monotone machine is a program.** -/
theorem exists_run {F : List Bool → ℕ → Option Bool} (hF : IsMachine F) :
    ∃ c, out (run c) = out F := by
  obtain ⟨c, hc⟩ := Code.exists_code.mp (show Partrec fun a : List Bool × ℕ =>
    (Part.some (F a.1 a.2) : Part (Option Bool)) from hF.computable)
  exact ⟨c, out_run hF fun w i => by rw [hc]; simp⟩

/-! ### A choice between two machines, and the universal machine -/

/-- Read one bit, then behave like `F` or like `G`. -/
def branch (F G : List Bool → ℕ → Option Bool) : List Bool → ℕ → Option Bool
  | [], _ => none
  | b :: w, i => bif b then F w i else G w i

theorem isMachine_branch {F G : List Bool → ℕ → Option Bool} (hF : IsMachine F)
    (hG : IsMachine G) : IsMachine (branch F G) where
  computable := by
    have h : Computable fun a : List Bool × ℕ => a.1.head?.bind fun b =>
        bif b then F a.1.tail a.2 else G a.1.tail a.2 := by
      refine Computable.option_bind (Primrec.list_head?.to_comp.comp .fst) ?_
      have t : Computable fun a : (List Bool × ℕ) × Bool => a.1.1.tail :=
        Primrec.list_tail.to_comp.comp (Computable.fst.comp .fst)
      have i : Computable fun a : (List Bool × ℕ) × Bool => a.1.2 := Computable.snd.comp .fst
      exact Computable.cond .snd (hF.computable.comp t i) (hG.computable.comp t i)
    refine h.of_eq fun a => ?_
    obtain ⟨_ | ⟨b, w⟩, i⟩ := a <;> rfl
  mono {w v i b} h := by
    cases w with
    | nil => cases h
    | cons c w =>
      cases c
      · exact hG.mono h
      · exact hF.mono h

/-- Read a number written as ones and a zero, add `k`, and run that program. -/
def universalFrom (k : ℕ) (w : List Bool) (i : ℕ) : Option Bool :=
  bif decide (w.findIdx not < w.length) then
    run (ofNat Code (k + w.findIdx not)) (w.drop (w.findIdx not + 1)) i else none

/-- **The universal machine.** -/
def universal : List Bool → ℕ → Option Bool := universalFrom 0

theorem universalFrom_eq (k : ℕ) :
    universalFrom k = branch (universalFrom (k + 1)) (run (ofNat Code k)) := by
  funext w i
  cases w with
  | nil => rfl
  | cons b w =>
    cases b
    · simp [universalFrom, branch, List.findIdx_cons]
    · simp [universalFrom, branch, List.findIdx_cons, Nat.add_assoc, Nat.add_comm 1]

theorem isMachine_universalFrom (k : ℕ) : IsMachine (universalFrom k) where
  computable := by
    have idx : Primrec fun a : List Bool × ℕ => a.1.findIdx not :=
      Primrec.list_findIdx .fst (Primrec.not.comp .snd)
    have h : Primrec fun a : List Bool × ℕ => universalFrom k a.1 a.2 := by
      refine Primrec.cond (Primrec.nat_lt.decide.comp idx (Primrec.list_length.comp .fst)) ?_
        (.const none)
      refine primrec_run.comp (.pair ?_ (.pair ?_ .snd))
      · exact (Primrec.ofNat Code).comp (Primrec.nat_add.comp (.const k) idx)
      · exact Primrec.list_drop.comp (Primrec.succ.comp idx) .fst
    exact h.to_comp
  mono {w v i b} h := by
    induction w generalizing k with
    | nil => cases h
    | cons c w ih =>
      rw [universalFrom_eq] at h ⊢
      cases c
      · exact run_mono h
      · exact ih (k + 1) h

theorem isMachine_universal : IsMachine universal := isMachine_universalFrom 0

/-- The machine that prints a given computable sequence and ignores its tape. -/
theorem isMachine_print {ω : ℕ → Bool} (h : Computable ω) : IsMachine fun _ i => some (ω i) where
  computable := Computable.option_some.comp (h.comp .snd)
  mono h := h

end Universal
