/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.LimitDescent
import LocaleLean.Integration.LocalDeadlines

/-! # Deadlines using only the observed swings

On a patch of uniform convergence the swings are small. Conversely,
once convergence to a continuous real is available locally on some
cover, bounds on swings suffice to transport it to any other patch.
The testimony of each auxiliary patch is needed at just one late time.
-/

open scoped LocaleIntegral
namespace LocaleLean.Integration.ObservationFiltration
open SigmaValuation SigmaCompleteLattice Conditioning Reals
open SigmaSublocale (IsFitted)
noncomputable section
universe u
variable {X Y Z : Type u} [SigmaFrame X] [SigmaFrame Y] [SigmaFrame Z]
  {μ : SigmaValuation X} [IsFiniteValuation μ] {ν : SigmaValuation Y} [IsFiniteValuation ν]
  {G : ObservationFiltration μ} {s : ℕ → L¹ₗ μ} {x : L¹ₗ μ}
  {b : X →σ Y} {J : Y →σ Z} {F : C Y} {V : Y}

/-- Close estimates at two times constrain the same real on a
nonempty later cell. No evaluation at an individual point is needed. -/
theorem Within.no_swings (mart : G.Martingale s) {t : ℝ}
    (h : G.Within s F b V (t / 2)) :
    ∃ N, b (G.swings s t N) ⊓ V = ⊥ := by
  obtain ⟨N, ok⟩ := h
  refine ⟨N, swings_off_iff.mpr ?_⟩
  intro n en m em j hit
  let i := (G.refine em).parent j
  obtain ⟨p, q, p₁, q₁, c⟩ := ok n en i
  obtain ⟨r, d, r₁, d₁, e⟩ := ok m (en.trans em) j
  have sub := inf_le_inf_right V (b.monotone ((G.refine em).le_parent j))
  have overlap : max p r < min q d := by
    by_contra! bad
    have z := le_inf (sub.trans c) e
    rw [← F.map_inf, gen_inf_gen, gen_eq_bot_of_ge bad, F.map_bot] at z
    exact hit (bot_unique z)
  have l : (p : ℝ) < d := by
    exact_mod_cast ((le_max_left _ _).trans_lt (overlap.trans_le (min_le_right _ _)))
  have u : (r : ℝ) < q := by
    exact_mod_cast ((le_max_right _ _).trans_lt (overlap.trans_le (min_le_left _ _)))
  rw [mart.quote_parent em, abs_le]
  dsimp only [i] at p₁ q₁
  constructor <;> linarith only [p₁, q₁, r₁, d₁, l, u]

omit [IsFiniteValuation μ] in
private theorem by_cells (P : Observation μ) {A B : Y}
    (ok : ∀ j, b (P.cell j) ⊓ A ≤ B) : A ≤ B := by
  have le (I : Finset P.Index) : b (I.sup P.cell) ⊓ A ≤ B := by
    classical
    induction I using Finset.induction_on with
    | empty => simp
    | insert j I _ ih =>
      rw [Finset.sup_insert, b.map_sup, inf_sup_right]
      exact sup_le (ok j) ih
  simpa only [P.cover, b.map_top, top_inf_eq] using le Finset.univ

/-- Local uniform convergence elsewhere on a cover and small swings
on V give the requested tolerance on V itself. -/
theorem within_of_no_swings (mart : G.Martingale s) {W : ℕ → Y} (cov : σSup W = ⊤)
    (good : ∀ j, G.RealOn s F b (W j)) {N : ℕ} {r t : ℝ} (lt : r < t)
    (off : b (G.swings s r N) ⊓ V = ⊥) : G.Within s F b V t := by
  let δ := (t - r) / 2
  have pos : 0 < δ := half_pos (sub_pos.mpr lt)
  have room : r + δ < t := by unfold δ; linarith
  refine ⟨N, fun n en i => ?_⟩
  let P := G.atTime n
  let v := P.quote (s n) i
  obtain ⟨p, pl, ph⟩ := exists_rat_btwn (show v - t < v - (r + δ) by linarith)
  obtain ⟨q, ql, qh⟩ := exists_rat_btwn (show v + (r + δ) < v + t by linarith)
  refine ⟨p, q, pl, qh, ?_⟩
  suffices b (P.cell i) ⊓ V ⊓ σSup W ≤ F (gen p q) by rwa [cov, inf_top_eq] at this
  rw [SigmaFrame.inf_σSup_eq]
  apply σSup_le
  intro j
  obtain ⟨M, ok⟩ := good j δ pos
  let m := max n M
  let Q := G.atTime m
  have em : n ≤ m := le_max_left _ _
  apply by_cells (b := b) Q
  intro a
  by_cases z : b (Q.cell a) ⊓ (b (P.cell i) ⊓ V ⊓ W j) = ⊥
  · exact z.le.trans bot_le
  have sub : Q.cell a ≤ P.cell i := by
    rcases (G.refine em).decides i a with le | d
    · exact le
    have dj : Disjoint (b (Q.cell a)) (b (P.cell i)) := by
      rw [disjoint_iff, ← b.map_inf, d.eq_bot, b.map_bot]
    exact (z (dj.mono_right (inf_le_left.trans inf_le_left)).eq_bot).elim
  have hit : b (Q.cell a) ⊓ V ≠ ⊥ := fun e =>
    z (bot_unique ((inf_le_inf_left _ (inf_le_left.trans inf_le_right)).trans e.le))
  have early : Q.quote (s n) a = v := by
    have table : P.table (P.quote (s n)) = s n := mart le_rfl
    have c := P.table_on (P.quote (s n)) i sub
    rw [table] at c
    rw [Observation.quote, c]
    exact mul_div_cancel_right₀ _ (Q.weight_pos a).ne'
  have gap := swings_off_iff.mp off n en m em a hit
  change |Q.quote (s m) a - Q.quote (s n) a| ≤ r at gap
  rw [early, abs_le] at gap
  obtain ⟨l, u, lo, hi, inF⟩ := ok m (le_max_right _ _) a
  change Q.quote (s m) a - δ < (l : ℝ) at lo
  change (u : ℝ) < Q.quote (s m) a + δ at hi
  have a₁ : (p : ℝ) ≤ l := by linarith only [gap, ph, lo]
  have a₂ : (u : ℝ) ≤ q := by linarith only [gap, ql, hi]
  exact (inf_le_inf_left _ inf_le_right).trans
    (inF.trans (F.monotone (gen_le_gen (by exact_mod_cast a₁) (by exact_mod_cast a₂))))

omit [IsFiniteValuation μ] in
/-- A rational interval bound on a lifted patch reflects back along
an injective homomorphism. -/
theorem Within.reflect (inj : Function.Injective J) {t : ℝ}
    (h : G.Within s (C.pullback J F) (J.comp b) (J V) t) :
    G.Within s F b V t := by
  obtain ⟨N, ok⟩ := h
  refine ⟨N, fun n hn i => ?_⟩
  obtain ⟨p, q, lo, hi, sub⟩ := ok n hn i
  refine ⟨p, q, lo, hi, ?_⟩
  rw [← inf_eq_left]
  apply inj
  rw [J.map_inf, J.map_inf]
  exact inf_eq_left.mpr sub

end
end LocaleLean.Integration.ObservationFiltration
