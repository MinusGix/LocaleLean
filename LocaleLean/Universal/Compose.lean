/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.Interleaving
import LocaleLean.Universal.Balance

/-! # Announce a number, then run the machine with that number

`announce c` is the word of `c` ones and a zero. The mass that a universal prior `M` gives to it
measures how simple the number `c` is, and it depends on the machine only up to a constant.

`compose`: let `K` be a computable family of machines. Up to one constant, which does not depend on
`c`, a universal prior gives every word at least the mass of `announce c` times the mass that the
machine `K c` gives to the word. So to use a machine from a family costs the price of its number.

The machine `pipe` that shows this reads `c` with the coins at even places of the tape and runs
`K c` on the coins at odd places. The two are independent.
-/

open MeasureTheory CantorSpace.ClosedNull

namespace Universal
open Semimeasure

/-- The number `c` as `c` ones and a zero. -/
def announce (c : ℕ) : List Bool := pre (headed never c) (c + 1)

/-- A computable family of monotone machines. -/
structure IsFamily (K : ℕ → List Bool → ℕ → Option Bool) : Prop where
  computable : Computable fun p : ℕ × List Bool × ℕ => K p.1 p.2.1 p.2.2
  mono {c : ℕ} {w v : List Bool} {i : ℕ} {b : Bool} : K c w i = some b → K c (w ++ v) i = some b

theorem IsFamily.machine {K : ℕ → List Bool → ℕ → Option Bool} (hK : IsFamily K) (c : ℕ) :
    IsMachine (K c) where
  computable := hK.computable.comp (.pair (.const c) .id)
  mono := hK.mono

/-! ### Two halves of the tape -/

/-- The bits of `w` at the places `2 i + k`. -/
def half (k : ℕ) (w : List Bool) : List Bool :=
  pre (fun i => w.getD (2 * i + k) false) (w.length / 2)

theorem half_pre {k : ℕ} (hk : k < 2) (τ : ℕ → Bool) (m : ℕ) :
    half k (pre τ (2 * m)) = pre (fun i => τ (2 * i + k)) m := by
  rw [half, length_pre, Nat.mul_div_cancel_left m two_pos]
  refine pre_congr fun i hi => ?_
  simp [pre, show 2 * i + k < 2 * m by omega]

theorem half_append {k : ℕ} (hk : k < 2) (w v : List Bool) :
    ∃ u, half k (w ++ v) = half k w ++ u := by
  have le : w.length / 2 ≤ (w ++ v).length / 2 :=
    Nat.div_le_div_right (by rw [List.length_append]; omega)
  refine ⟨(half k (w ++ v)).drop (w.length / 2), ?_⟩
  conv_lhs => rw [← List.take_append_drop (w.length / 2) (half k (w ++ v))]
  congr 1
  rw [half, take_pre _ le, half]
  refine pre_congr fun i hi => ?_
  simp [List.getElem?_append_left (show 2 * i + k < w.length by omega)]

theorem primrec_half (k : ℕ) : Primrec (half k) := by
  refine Primrec.list_map (Primrec.list_range.comp
    (Primrec.nat_div.comp Primrec.list_length (.const 2))) ?_
  exact (Primrec.list_getD false).comp .fst
    (Primrec.nat_add.comp (Primrec.nat_double.comp .snd) (.const k))

/-- Read a number `c` from what `G` prints on one half of the tape and run `K c` on the other. -/
def pipe (G : List Bool → ℕ → Option Bool) (K : ℕ → List Bool → ℕ → Option Bool) (w : List Bool)
    (i : ℕ) : Option Bool :=
  (scan G (half 0 w) w.length).bind fun s => s.bind fun c => K c (half 1 w) i

variable {G : List Bool → ℕ → Option Bool} {K : ℕ → List Bool → ℕ → Option Bool}

theorem isMachine_pipe (hG : IsMachine G) (hK : IsFamily K) : IsMachine (pipe G K) where
  computable := by
    have s : Computable fun p : List Bool × ℕ => scan G (half 0 p.1) p.1.length :=
      (computable_scan hG).comp ((primrec_half 0).to_comp.comp .fst)
        (Primrec.list_length.to_comp.comp .fst)
    refine Computable.option_bind s (Computable.option_bind .snd ?_)
    exact hK.computable.comp (.pair .snd (.pair
      ((primrec_half 1).to_comp.comp (Computable.fst.comp (Computable.fst.comp .fst)))
      (Computable.snd.comp (Computable.fst.comp .fst))))
  mono {w v i b} h := by
    obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c, rfl, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨lt, ones, z⟩ := scan_zero.mp hs
    obtain ⟨u, hu⟩ := half_append (k := 0) (by omega) w v
    obtain ⟨u', hu'⟩ := half_append (k := 1) (by omega) w v
    have hs' : scan G (half 0 (w ++ v)) (w ++ v).length = some (some c) := by
      rw [hu]
      exact scan_zero.mpr ⟨by rw [List.length_append]; omega, fun j hj => hG.mono (ones j hj),
        hG.mono z⟩
    rw [pipe, hs', hu']
    exact hK.mono h

theorem measurableSet_says {F : List Bool → ℕ → Option Bool} (y : List Bool) :
    MeasurableSet {τ | ∃ n, Says F (pre τ n) y} := by
  simp only [Set.ofPred_exists]
  exact .iUnion fun n => firstTerms.le n _ ⟨{w | Says F w y}, trivial, rfl⟩

theorem measurableSet_begins (hG : IsMachine G) (ω : ℕ → Bool) (n : ℕ) :
    MeasurableSet {τ | ∀ j < n, out G τ j = some (ω j)} := by
  convert measurable_out hG (measurableSet_cyl (pre (fun i => some (ω i)) n)) using 1
  ext τ
  exact mem_cyl_pre.symm

/-- **The two halves are independent.** -/
theorem mass_pipe (hG : IsMachine G) (hK : IsFamily K) (c : ℕ) (y : List Bool) :
    (predictor hG).mass (announce c) * (predictor (hK.machine c)).mass y ≤
      (predictor (isMachine_pipe hG hK)).mass y := by
  rw [announce, predictor_eq, mass_eq_says, mass_eq_says]
  set A := {τ : ℕ → Bool | ∀ j < c + 1, out G τ j = some (headed never c j)}
  set B := {τ : ℕ → Bool | ∃ n, Says (K c) (pre τ n) y}
  have mA : MeasurableSet A := measurableSet_begins hG _ _
  have mB : MeasurableSet B := measurableSet_says y
  have e : coins.real A * coins.real B = coins.real (Interleaving.split ⁻¹' (A ×ˢ B)) := by
    rw [measureReal_def, measureReal_def, measureReal_def,
      Interleaving.mp.measure_preimage (mA.prod mB).nullMeasurableSet, Measure.prod_prod,
      ENNReal.toReal_mul]
  rw [e]
  refine measureReal_mono ?_
  rintro τ ⟨hA, hB⟩
  have hA : Interleaving.left τ ∈ A := hA
  have hB : Interleaving.right τ ∈ B := hB
  have l : Interleaving.left τ = fun i => τ (2 * i + 0) := funext (Interleaving.left_apply τ)
  have r : Interleaving.right τ = fun i => τ (2 * i + 1) := funext (Interleaving.right_apply τ)
  rw [l] at hA
  rw [r] at hB
  obtain ⟨m₁, h₁⟩ := exists_stage hG hA
  obtain ⟨m₂, h₂⟩ := hB
  let m := max (max m₁ m₂) (c + 1)
  have at0 : ∀ j < c + 1, G (pre (fun i => τ (2 * i + 0)) m) j = some (headed never c j) :=
    fun j hj => hG.mono_pre ((le_max_left _ _).trans (le_max_left _ _)) (h₁ j hj)
  have s : scan G (half 0 (pre τ (2 * m))) (pre τ (2 * m)).length = some (some c) := by
    rw [half_pre (by omega), length_pre]
    refine scan_zero.mpr ⟨?_, fun j hj => ?_, ?_⟩
    · have : c + 1 ≤ m := le_max_right _ _
      omega
    · rw [at0 j (by omega), headed_lt hj]
    · rw [at0 c (Nat.lt_succ_self c), headed_self]
  refine ⟨2 * m, fun j hj => ?_⟩
  rw [pipe, s, half_pre (by omega)]
  exact (hK.machine c).mono_pre ((le_max_right _ _).trans (le_max_left _ _)) (h₂ j hj)

/-- **To use a machine from a computable family costs the price of its number**, up to one constant
for the family. -/
theorem compose {M : Semimeasure} (u : IsUniversal Predictors M) (hK : IsFamily K) :
    ∃ w > 0, ∀ c y, w * M.mass (announce c) * (predictor (hK.machine c)).mass y ≤ M.mass y := by
  obtain ⟨G, hG, rfl⟩ := u.1
  obtain ⟨w, hw, h⟩ := u.2 _ ⟨_, isMachine_pipe hG hK, rfl⟩
  refine ⟨w, hw, fun c y => ?_⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (mass_pipe hG hK c y) hw.le).trans (h y)

end Universal
