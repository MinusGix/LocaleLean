/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.LayerAdd
import LocaleLean.Integration.Clopen
import LocaleLean.Integration.Notation
import Mathlib.Data.Nat.Pairing

/-! # Clopen series for lower functions

Visit each certificate C ≤ {f > r} and rational target q < r infinitely
often. Pay r - q on C wherever the running total has not passed q. Its
cuts remain clopen at every finite stage. Repeated visits force the sum
above q on C, without ever exceeding f.
-/

open scoped LocaleIntegral ENNReal
namespace LocaleLean.Integration
open LowerFunction SigmaCompleteLattice
noncomputable section
variable {X : Type*} [SigmaFrame X]

/-- The only basis hypothesis needed for the series construction. -/
def ClopenGenerated (X : Type*) [SigmaFrame X] : Prop :=
  ∀ U : X, ∃ C : ℕ → Clopen X, σSup (fun n => (C n).elt) = U

namespace ClopenSeries

private structure Table (f : 𝓛₊ X) where
  val : 𝓛₊ X
  le : val ≤ f
  cuts : ∀ q, ∃ V, IsCompl (val.above q) V

private structure Request (f : 𝓛₊ X) where
  q : ℚ
  r : ℚ
  lt : q < r
  C : Clopen X
  le : C.elt ≤ f.above r

variable {f : 𝓛₊ X}

private def start (f : 𝓛₊ X) : Table f where
  val := 0
  le := bot_le
  cuts q := by
    rw [zero_above]
    split
    · exact ⟨_, isCompl_top_bot⟩
    · exact ⟨_, isCompl_bot_top⟩

private def region (s : Table f) (a : Request f) : Clopen X :=
  a.C ⊓ (Clopen.ofIsCompl (s.cuts a.q).choose_spec)ᶜ

private def advance (s : Table f) (a : Request f) : Table f where
  val := s.val + step (a.r - a.q) (region s a).elt
  le := by
    intro t
    rw [add_step_above]
    refine sup_le (s.le t) ?_
    rcases le_total t a.r with h | h
    · exact inf_le_left.trans (inf_le_left.trans (a.le.trans (f.antitone h)))
    · have hs := s.val.antitone (show a.q ≤ t - (a.r - a.q) by linarith)
      exact ((s.cuts a.q).choose_spec.symm.disjoint.mono inf_le_right hs).le_bot.trans bot_le
  cuts t := by
    rw [add_step_above]
    exact ⟨_, (s.cuts t).choose_spec.sup_inf
      ((region s a).isCompl'.inf_sup (s.cuts _).choose_spec)⟩

private theorem advance_pass (s : Table f) (a : Request f) {t : ℚ} (ht : t ≤ a.q)
    (h : a.C.elt ≤ s.val.above (t - (a.r - a.q))) :
    a.C.elt ≤ (advance s a).val.above t := by
  change _ ≤ (s.val + step _ (region s a).elt).above t
  have hl : (region s a).elt ≤ a.C.elt := inf_le_left
  rw [add_step_above, inf_eq_left.mpr (hl.trans h)]
  have hc := (s.cuts a.q).choose_spec.sup_eq_top
  calc a.C.elt = a.C.elt ⊓ (s.val.above a.q ⊔ (s.cuts a.q).choose) := by rw [hc, inf_top_eq]
       _ ≤ _ := by
         rw [inf_sup_left]
         exact sup_le_sup (inf_le_right.trans (s.val.antitone ht)) le_rfl

private theorem schedule (base : ClopenGenerated X) (f : 𝓛₊ X) :
    ∃ a : ℕ → Request f, ∀ q r : ℚ, q < r → ∃ C : ℕ → Clopen X,
      σSup (fun i => (C i).elt) = f.above r ∧
      ∀ i k : ℕ, ∃ n ≥ k, (a n).q = q ∧ (a n).r = r ∧ (a n).C = C i := by
  choose C hc using fun r => base (f.above r)
  let T := { p : ℚ × ℚ // p.1 < p.2 }
  let : Nonempty T := ⟨⟨(0, 1), zero_lt_one⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (T × ℕ)
  let make (p : T × ℕ) : Request f :=
    ⟨p.1.val.1, p.1.val.2, p.1.property, C p.1.val.2 p.2,
      (le_σSup (fun i => (C p.1.val.2 i).elt) p.2).trans (hc _).le⟩
  refine ⟨fun n => make (e (Nat.unpair n).1), fun q r h => ⟨C r, hc r, ?_⟩⟩
  intro i k
  obtain ⟨j, hj⟩ := he (⟨(q, r), h⟩, i)
  exact ⟨Nat.pair j k, Nat.right_le_pair j k, by simp [Nat.unpair_pair, hj, make]⟩

/-- Exact equality of lower functions, including infinite values. -/
theorem exists_series (base : ClopenGenerated X) (f : 𝓛₊ X) :
    ∃ (c : ℕ → ℚ) (D : ℕ → Clopen X), (∀ n, 0 < c n) ∧
      supSeq (fun n => ∑ i ∈ Finset.range n, step (c i) (D i).elt) = f := by
  obtain ⟨a, ha⟩ := schedule base f
  let s (n : ℕ) := Nat.rec (motive := fun _ => Table f) (start f) (fun i b => advance b (a i)) n
  let c := fun i => (a i).r - (a i).q
  let D := fun i => region (s i) (a i)
  have hs (n : ℕ) : (s n).val = ∑ i ∈ Finset.range n, step (c i) (D i).elt := by
    induction n with
    | zero => rw [Finset.sum_range_zero]; rfl
    | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl
  have hm : Monotone (fun n => (s n).val) :=
    monotone_nat_of_le_succ fun n => le_add_self (s n).val (step (c n) (D n).elt)
  refine ⟨c, D, fun i => sub_pos.mpr (a i).lt, ?_⟩
  rw [← funext hs]
  refine le_antisymm (supSeq_le fun n => (s n).le) ?_
  intro q
  rw [f.rounded q]
  apply higher_le
  intro r hr
  obtain ⟨C, hc, visits⟩ := ha q r hr
  rw [← hc]
  apply σSup_le
  intro i
  have rise (k : ℕ) (t : ℚ) (ht : t ≤ q) (hk : t < k * (r - q)) :
      ∃ n, (C i).elt ≤ (s n).val.above t := by
    induction k generalizing t with
    | zero =>
      refine ⟨0, ?_⟩
      rw [(s 0).val.negative t (by simpa using hk)]
      exact le_top
    | succ k ih =>
      push_cast at hk
      obtain ⟨m, hm'⟩ := ih (t - (r - q)) (by linarith) (by linarith)
      obtain ⟨n, hn, hq, hr', hC⟩ := visits i m
      refine ⟨n + 1, ?_⟩
      rw [← hC]
      apply advance_pass (s n) (a n) (by rwa [hq])
      rw [hC, hr', hq]
      exact hm'.trans (hm hn _)
  obtain ⟨k, hk⟩ := exists_nat_gt (q / (r - q))
  obtain ⟨n, hn⟩ := rise k q le_rfl ((div_lt_iff₀ (sub_pos.mpr hr)).mp hk)
  exact hn.trans (le_supSeq (fun j => (s j).val) n q)

end ClopenSeries
end
end LocaleLean.Integration
