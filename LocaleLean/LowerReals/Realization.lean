/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.LowerReals.Continuous
import LocaleLean.Regularity

/-! # When does a nonnegative lower function come from a real function?

Separate each stricter threshold from the outside of a weaker one by an
open. The separators generate the missing lower rays. A countable open
cover by bounded regions makes their join top, excluding infinity.
-/

namespace LocaleLean.LowerFunction
open Reals Integration SigmaCompleteLattice SigmaSublocale
noncomputable section
variable {X : Type*} [SigmaFrame X] (f : LowerFunction X)

/-- Positive evidence for a finite bound, locally on a countable cover. -/
def LocallyBounded : Prop :=
  ∃ U : ℕ → X, σSup U = ⊤ ∧ ∀ n : ℕ, f.above n ⊓ U n = ⊥

/-- For p < q an open separates {f > q} from the outside of {f > p}. -/
def SeparatedCuts : Prop := ∀ p q : ℚ, p < q → WellInside (f.above q) (f.above p)

theorem separatedCuts_toLower (F : NonnegFunction X) : F.toLower.SeparatedCuts := by
  intro p q hpq
  refine ⟨F.toC (lowerRay q), ?_, ?_⟩
  · rw [NonnegFunction.toLower_above, ← F.toC.map_inf,
      upperRay_inf_lowerRay_of_le le_rfl, F.toC.map_bot]
  · rw [NonnegFunction.toLower_above, ← F.toC.map_sup,
      upperRay_sup_lowerRay_of_lt hpq, F.toC.map_top]

theorem locallyBounded_toLower (F : NonnegFunction X) : F.toLower.LocallyBounded := by
  refine ⟨fun n => F.toC (lowerRay n), top_unique ?_, fun n => ?_⟩
  · rw [← F.toC.map_top, top_eq_σiSup_gen, F.toC.map_σiSup]
    apply σiSup_le
    rintro ⟨p, q⟩
    obtain ⟨n, hn⟩ := exists_nat_gt q
    obtain ⟨m, hm⟩ := exists_nat_gt ((n : ℚ) - p)
    refine le_trans (F.toC.monotone ?_) (le_σSup (fun k => F.toC (lowerRay k)) n)
    exact (gen_le_gen (by linarith : (n : ℚ) - m ≤ p) hn.le).trans
      (le_σSup (fun i => gen ((n : ℚ) - i) n) m)
  · rw [NonnegFunction.toLower_above, ← F.toC.map_inf,
      upperRay_inf_lowerRay_of_le le_rfl, F.toC.map_bot]

private structure Below where
  test : ℚ → X
  mono : Monotone test
  disj : ∀ p, f.above p ⊓ test p = ⊥
  cover : ∀ p q, p < q → f.above p ⊔ test q = ⊤
  round : ∀ q U, (∀ s, s < q → test s ≤ U) → test q ≤ U

private theorem exists_below (h : f.SeparatedCuts) : Nonempty (Below f) := by
  unfold SeparatedCuts WellInside at h
  choose! b hd hc using h
  let B (q : ℚ) := σiSup fun t : ℚ × ℚ =>
    if t.1 < t.2 ∧ t.2 < q then b t.1 t.2 else ⊥
  have leB {p r q : ℚ} (hp : p < r) (hr : r < q) : b p r ≤ B q :=
    le_σiSup_of_cond (P := fun t : ℚ × ℚ => t.1 < t.2 ∧ t.2 < q)
      (fun t => b t.1 t.2) (p, r) ⟨hp, hr⟩
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro p q hp
    apply σiSup_cond_le
    exact fun _ ht => leB ht.1 (ht.2.trans_le hp)
  · intro p
    apply bot_unique
    unfold B
    rw [inf_σiSup_eq]
    apply σiSup_le
    rintro ⟨a, r⟩
    split
    next e => exact (inf_le_inf_right _ (f.antitone e.2.le)).trans (hd a r e.1).le
    · rw [inf_bot_eq]
  · intro p q hp
    obtain ⟨r, h₁, h₂⟩ := exists_between hp
    exact top_unique ((hc p r h₁).ge.trans (sup_le_sup le_rfl (leB h₁ h₂)))
  · intro q U hu
    apply σiSup_cond_le
    intro t ht
    obtain ⟨s, h₁, h₂⟩ := exists_between ht.2
    exact (leB ht.1 h₁).trans (hu s h₂)

private theorem below_top (B : Below f) (hb : f.LocallyBounded) :
    σSup (fun n : ℕ => B.test n) = ⊤ := by
  obtain ⟨U, hu, hd⟩ := hb
  apply top_unique
  rw [← hu]
  apply σSup_le
  intro n
  refine le_trans ?_ (le_σSup (fun i => B.test i) (n + 1))
  have e := B.cover n (↑(n + 1 : ℕ)) (by exact_mod_cast Nat.lt_succ_self n)
  calc
    U n = U n ⊓ (f.above n ⊔ B.test (↑(n + 1 : ℕ))) := by rw [e, inf_top_eq]
    _ ≤ _ := by rw [SigmaFrame.inf_sup_left, inf_comm, hd, bot_sup_eq]; exact inf_le_right

private def interval (B : Below f) (t : RealGen) : X := f.above t.1 ⊓ B.test t.2

private theorem respects (B : Below f) (hb : f.LocallyBounded) {x y}
    (h : Reals.relation x y) :
    FreeσFrame.lift (interval f B) x = FreeσFrame.lift (interval f B) y := by
  cases h with
  | R1 p q r s =>
    simp only [SigmaFrameHom.map_inf, formalInterval, FreeσFrame.lift_unit, interval]
    rw [inf_inf_inf_comm]
    congr 1
    · rcases le_total p r with h | h
      · rw [max_eq_right h, inf_eq_right.mpr (f.antitone h)]
      · rw [max_eq_left h, inf_eq_left.mpr (f.antitone h)]
    · rcases le_total q s with h | h
      · rw [min_eq_left h, inf_eq_left.mpr (B.mono h)]
      · rw [min_eq_right h, inf_eq_right.mpr (B.mono h)]
  | R2 p q r s h₁ h₂ h₃ =>
    simp only [SigmaFrameHom.map_sup, formalInterval, FreeσFrame.lift_unit, interval]
    refine le_antisymm (sup_le (inf_le_inf le_rfl (B.mono h₃))
      (inf_le_inf (f.antitone h₁) le_rfl)) ?_
    nth_rw 1 [← inf_top_eq (f.above p ⊓ B.test s)]
    rw [← B.cover r q h₂, SigmaFrame.inf_sup_left]
    exact sup_le (le_sup_of_le_right (le_inf inf_le_right (inf_le_left.trans inf_le_right)))
      (le_sup_of_le_left (le_inf (inf_le_left.trans inf_le_left) inf_le_right))
  | R3 p q =>
    rw [formalInterval, FreeσFrame.lift_unit, SigmaFrameHom.map_σiSup_if]
    simp_rw [FreeσFrame.lift_unit]
    apply le_antisymm
    · change f.above p ⊓ B.test q ≤ _
      rw [f.rounded, higher, σiSup_inf_eq]
      apply σiSup_le
      intro r
      split
      next hr =>
        -- Round the second endpoint by distributing the meet through
        -- the countable join of smaller tests.
        have e : B.test q = σiSup (fun s => if s < q then B.test s else ⊥) :=
          le_antisymm (B.round q _ fun s hs =>
            le_σiSup_of_cond (P := fun t => t < q) B.test s hs)
            (σiSup_cond_le B.test _ fun _ hs => B.mono hs.le)
        rw [e, inf_σiSup_eq]
        apply σiSup_le
        intro s
        split
        next hs =>
          rcases lt_or_ge r s with h | h
          · exact le_σiSup_of_cond (P := fun t : RealGen => p < t.1 ∧ t.1 < t.2 ∧ t.2 < q)
              (interval f B) (r, s) ⟨hr, h, hs⟩
          · exact (inf_le_inf_left _ (B.mono h)).trans ((B.disj r).le.trans bot_le)
        · rw [inf_bot_eq]; exact bot_le
      · rw [bot_inf_eq]; exact bot_le
    · apply σiSup_cond_le
      exact fun _ h => inf_le_inf (f.antitone h.1.le) (B.mono h.2.2.le)
  | R4 =>
    rw [SigmaFrameHom.map_top, SigmaFrameHom.map_σiSup]
    simp_rw [FreeσFrame.lift_unit]
    symm
    apply top_unique
    rw [← below_top f B hb]
    apply σSup_le
    intro n
    have e := le_σiSup (interval f B) (-1, n)
    change f.above (-1) ⊓ B.test n ≤ _ at e
    rw [f.negative (-1) (by norm_num), top_inf_eq] at e
    exact e

/-- Exact criterion for supplying the missing half of a nonnegative real cut. -/
theorem exists_toLower_iff :
    (∃ F : NonnegFunction X, F.toLower = f) ↔ f.SeparatedCuts ∧ f.LocallyBounded := by
  constructor
  · rintro ⟨F, rfl⟩
    exact ⟨separatedCuts_toLower F, locallyBounded_toLower F⟩
  rintro ⟨hs, hb⟩
  obtain ⟨B⟩ := exists_below f hs
  let F : C X := Reals.lift (interval f B) (respects f B hb)
  have rays (p : ℚ) : F (upperRay p) = f.above p := by
    rw [upperRay, F.map_σSup]
    simp only [F, lift_gen, interval]
    apply le_antisymm (σSup_le _ _ fun i => inf_le_left)
    conv_lhs => rw [← inf_top_eq (f.above p)]
    rw [← below_top f B hb, SigmaFrame.inf_σSup_eq]
    apply σSup_le
    intro n
    obtain ⟨m, hm⟩ := exists_nat_gt ((n : ℚ) - p)
    exact (inf_le_inf_left _ (B.mono (by linarith : (n : ℚ) ≤ p + m))).trans
      (le_σSup (fun i => f.above p ⊓ B.test (p + i)) m)
  refine ⟨NonnegFunction.posPart F, ?_⟩
  ext p
  rw [NonnegFunction.toLower_above, NonnegFunction.toC_posPart, C.posPart, C.max_upperRay,
    rays, C.ofReal_upperRay, propEmbed_apply]
  split
  next h => rw [f.negative p (by exact_mod_cast h), top_sup_eq]
  · rw [sup_bot_eq]

end
end LocaleLean.LowerFunction
