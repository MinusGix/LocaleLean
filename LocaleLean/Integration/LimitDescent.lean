/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.RealDeadlines

/-! # Deadlines alone make the limit continuous

No price for the limit has to be requested. On a patch with uniform
deadlines, a sufficiently late finite observation gives arbitrarily
narrow intervals for the real in the measured hull. Interpolating
between two rational intervals recovers all its cuts downstairs.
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
  {b : X →σ Y} {J : Y →σ Z} {F : C Z}

private def Between (J : Y →σ Z) (A B : Z) : Prop :=
  ∃ V, A ≤ J V ∧ J V ≤ B

private theorem Between.empty {A B : Z} (e : A = ⊥) : Between J A B :=
  ⟨⊥, e.le.trans_eq J.map_bot.symm, J.map_bot.le.trans bot_le⟩

private theorem Between.join {A B C : Z} (h : Between J A C) (k : Between J B C) :
    Between J (A ⊔ B) C := by
  obtain ⟨U, u, hu⟩ := h
  obtain ⟨V, v, hv⟩ := k
  refine ⟨U ⊔ V, ?_, ?_⟩ <;> rw [J.map_sup]
  · exact sup_le_sup u v
  · exact sup_le hu hv

private theorem Between.countable {A : ℕ → Z} {B : Z} (h : ∀ n, Between J (A n) B) :
    Between J (σSup A) B := by
  unfold Between at h
  choose V sub le using h
  exact ⟨σSup V, by rw [J.map_σSup]; exact σSup_le_σSup sub,
    by rw [J.map_σSup]; exact σSup_le _ _ le⟩

private theorem Between.indexed {ι : Type*} [Encodable ι] {A : ι → Z} {B : Z}
    (h : ∀ i, Between J (A i) B) : Between J (σiSup A) B := by
  apply Between.countable
  intro n
  split
  · exact h _
  · exact Between.empty rfl

private theorem Between.finite {ι : Type*} (S : Finset ι) {U : ι → Y} {A B : Z}
    (h : ∀ i, Between J (J (U i) ⊓ A) B) : Between J (J (S.sup U) ⊓ A) B := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sup_empty, J.map_bot, bot_inf_eq]; exact Between.empty rfl
  | insert i S _ ih =>
    rw [Finset.sup_insert, J.map_sup, inf_sup_right]
    exact (h i).join ih

private theorem Between.interval {A : Z} {V : Y} {p q r s a d : ℚ}
    (lo : d - a ≤ r - p) (hi : d - a ≤ q - s)
    (sub : A ≤ J V) (inside : A ≤ F (gen r s)) (narrow : J V ≤ F (gen a d)) :
    Between J A (F (gen p q)) := by
  by_cases e : A = ⊥
  · exact Between.empty e
  have overlap : max r a < min s d := by
    by_contra! h
    have z := le_inf inside (sub.trans narrow)
    rw [← F.map_inf, gen_inf_gen, gen_eq_bot_of_ge h, F.map_bot] at z
    exact e (bot_unique z)
  have left : r < d := (le_max_left _ _).trans_lt (overlap.trans_le (min_le_right _ _))
  have right : a < s := (le_max_right _ _).trans_lt (overlap.trans_le (min_le_left _ _))
  exact ⟨V, sub, narrow.trans (F.monotone (gen_le_gen (by linarith) (by linarith)))⟩

omit [IsFiniteValuation μ] in
private theorem between_intervals
    (localBounds : ∀ t : ℝ, 0 < t → ∃ V : ℕ → Y, σSup V = ⊤ ∧
      ∀ k, G.Within s F (J.comp b) (J (V k)) t)
    {p q r d : ℚ} (lo : p < r) (hi : d < q) : Between J (F (gen r d)) (F (gen p q)) := by
  let t := min (r-p) (q-d) / 2
  have pos : 0 < t := by unfold t; exact half_pos (lt_min (sub_pos.mpr lo) (sub_pos.mpr hi))
  obtain ⟨V, cov, ok⟩ := localBounds t (by exact_mod_cast pos)
  suffices Between J (J (σSup V) ⊓ F (gen r d)) (F (gen p q)) by
    rwa [cov, J.map_top, top_inf_eq] at this
  rw [J.map_σSup, SigmaFrame.σSup_inf_eq]
  apply Between.countable
  intro k
  obtain ⟨N, bound⟩ := ok k
  let P := G.atTime N
  let K := J.comp b
  suffices Between J (K (Finset.univ.sup P.cell) ⊓ (J (V k) ⊓ F (gen r d)))
      (F (gen p q)) by rwa [P.cover, K.map_top, top_inf_eq] at this
  have map (S : Finset P.Index) : b (S.sup P.cell) = S.sup (fun i => b (P.cell i)) := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S _ ih => rw [Finset.sup_insert, b.map_sup, ih, Finset.sup_insert]
  change Between J (J (b _) ⊓ _) _
  rw [map]
  apply Between.finite
  intro i
  obtain ⟨a, z, low, high, cut⟩ := bound N le_rfl i
  have width : z - a ≤ t + t := by
    have h : (z : ℝ) - a ≤ (t : ℝ) + t := by linarith only [low, high]
    exact_mod_cast h
  have w : z - a ≤ min (r-p) (q-d) := width.trans_eq (add_halves _)
  rw [← inf_assoc, ← J.map_inf]
  apply Between.interval (w.trans (min_le_left _ _)) (w.trans (min_le_right _ _))
    inf_le_left inf_le_right
  rw [J.map_inf]
  exact cut

omit [IsFiniteValuation μ] in
/-- The interval bounds in a larger space force every real test
to come from the smaller space. -/
theorem Within.descend (inj : Function.Injective J)
    (localBounds : ∀ t : ℝ, 0 < t → ∃ V : ℕ → Y, σSup V = ⊤ ∧
      ∀ k, G.Within s F (J.comp b) (J (V k)) t) :
    ∃ f : C Y, C.pullback J f = F := by
  classical
  have basic (p q : ℚ) : Between J (F (gen p q)) (F (gen p q)) := by
    conv_lhs => rw [gen_eq_σiSup_interp, F.map_σiSup]
    apply Between.indexed
    intro i
    split
    next h => exact between_intervals localBounds h.1 h.2.2
    · exact Between.empty F.map_bot
  have all (W : Reals) : Between J (F W) (F W) := by
    conv_lhs => rw [eq_σiSup_gen_le W, F.map_σiSup]
    apply Between.indexed
    intro i
    split
    next le =>
      obtain ⟨A, sub, h⟩ := basic i.1 i.2
      exact ⟨A, sub, h.trans (F.monotone le)⟩
    · exact Between.empty F.map_bot
  have ex (W) : ∃ U, J U = F W := by
    obtain ⟨U, le, ge⟩ := all W
    exact ⟨U, le_antisymm ge le⟩
  choose f e using ex
  let g : C Y := {
    toFun := f
    map_bot' := inj (by rw [e, J.map_bot, F.map_bot])
    map_top' := inj (by rw [e, J.map_top, F.map_top])
    map_inf' A B := inj (by rw [e, J.map_inf, e, e, F.map_inf])
    map_σSup' D := inj (by
      rw [e, J.map_σSup, F.map_σSup]
      exact congrArg σSup (funext fun i => (e (D i)).symm)) }
  exact ⟨g, DFunLike.ext _ _ e⟩

omit [IsFiniteValuation μ] in
/-- Specialization to one common cover for all accuracies. -/
theorem RealOn.descend (inj : Function.Injective J) {V : ℕ → Y} (cov : σSup V = ⊤)
    (ok : ∀ k, G.RealOn s F (J.comp b) (J (V k))) :
    ∃ f : C Y, C.pullback J f = F :=
  Within.descend inj fun t pos => ⟨V, cov, fun i => ok i t pos⟩

/-- Any faithful fitted refinement with local later-cell estimates
already realizes the limiting class as a continuous real. -/
theorem version_of_deadlines (fit : IsFitted X) (fy : IsFitted Y)
    (faith : Random.IsFaithful ν) (hm : ∀ U, ν (b U) = μ U)
    (mart : G.Martingale s) (fix : G.condExp x = x) {V : ℕ → Y} (cov : σSup V = ⊤)
    (stable : ∀ i, G.StableOn s x b (V i)) :
    ∃ f : C Y, Version b hm x f ∧ ∀ i, G.RealOn s f b (V i) := by
  let J := embed ν fy
  let K := J.comp b
  have km (U) : mass ν fy (K U) = μ U := (mass_embed ν fy _).trans (hm U)
  have dec (U) : IsComplemented (K U) := complemented ν fy (b U)
  obtain ⟨F, ver⟩ := exists_of_complements K km dec (faithful ν fy) x
  have ok (i) : G.RealOn s F K (J (V i)) := by
    apply StableOn.real fit (faithful ν fy) mart fix ver
    intro t ht
    obtain ⟨N, good⟩ := stable i t ht
    refine ⟨N, fun n en m em k hit => good n en m em k ?_⟩
    intro e
    exact hit (((J.map_inf _ _).symm.trans (congrArg J e)).trans J.map_bot)
  obtain ⟨f, e⟩ := RealOn.descend (injective_of_faithful ν fy faith) cov ok
  have v : Version b hm x f := Version.reflect J (mass_embed ν fy) K km (fun _ => rfl)
    (e.symm ▸ ver)
  exact ⟨f, v, fun i => (stable i).real fit faith mart fix v⟩

/-- A single bounded price gives countably many martingales both
continuous limits and local uniform convergence on a common cover. -/
theorem martingales_continuous (fit : IsFitted X) {L : ℕ → ObservationFiltration μ}
    {a : ℕ → ℕ → L¹ₗ μ} {B : ℕ → ℝ}
    (mart : ∀ j, (L j).Martingale (a j)) (bound : ∀ j n, ‖a j n‖ ≤ B j) :
    ∃ (f : 𝓛₊ X) (hf : f ≤ 1) (V : ℕ → Space fit (boundedPrice μ f hf)),
      Monotone V ∧ σSup V = ⊤ ∧ (∀ n, IsComplemented (V n)) ∧
      ∀ j, ∃ (y : L¹ₗ μ) (F : C (Space fit (boundedPrice μ f hf))),
        ‖y‖ ≤ B j ∧ (L j).condExp y = y ∧
        Version (base fit (boundedPrice μ f hf)) (law_base fit (boundedPrice μ f hf)) y F ∧
        (∀ n, (L j).RealOn (a j) F (base fit (boundedPrice μ f hf)) (V n)) ∧
        SigmaSublocale.pullback (base fit (boundedPrice μ f hf)) ((L j).divergence (a j)) = ⊥ := by
  obtain ⟨y, f, hf, V, m, c, d, all⟩ := martingales_local fit mart bound
  refine ⟨f, hf, V, m, c, d, fun j => ?_⟩
  obtain ⟨le, fix, st, empty⟩ := all j
  obtain ⟨F, ver, real⟩ := version_of_deadlines fit (fitted fit _) (law_faithful fit _)
    (law_base fit _) (mart j) fix c st
  exact ⟨y j, F, le, fix, ver, real, empty⟩

end
end LocaleLean.Integration.ObservationFiltration
