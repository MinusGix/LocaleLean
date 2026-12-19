/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.TailLaws
import LocaleLean.Integration.MartingaleDivergence

/-! # A common cover for almost sure convergence

One bounded price gives local convergence deadlines for countably many
martingales on the same measured base. The observations, bounds, tolerances
and deadlines may differ between them. The original tables are unchanged.
-/

open scoped LocaleIntegral ENNReal
namespace LocaleLean.Integration.ObservationFiltration
open SigmaValuation SigmaCompleteLattice Conditioning
open SigmaSublocale (IsFitted)
noncomputable section
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
  {μ : SigmaValuation X} [IsFiniteValuation μ]

/-- Test the nth table and its limit on every later cell satisfying P. -/
def StableWhere (F : ObservationFiltration μ) (s : ℕ → L¹ₗ μ) (x : L¹ₗ μ)
    (P : X → Prop) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ n, ∀ i, P ((F.atTime m).cell i) →
    |(F.atTime m).quote (s n) i - (F.atTime m).quote x i| < t

/-- Every later cell meeting the patch must pass the accuracy test. -/
def StableOn (F : ObservationFiltration μ) (s : ℕ → L¹ₗ μ) (x : L¹ₗ μ)
    (b : X →σ Y) (V : Y) : Prop := F.StableWhere s x (fun C => b C ⊓ V ≠ ⊥)

variable {F : ObservationFiltration μ} {s : ℕ → L¹ₗ μ} {x : L¹ₗ μ}

omit [IsFiniteValuation μ] in
private theorem StableWhere.mono {P Q : X → Prop} (h : F.StableWhere s x P)
    (hq : ∀ C, Q C → P C) : F.StableWhere s x Q := by
  intro t ht
  obtain ⟨N, hn⟩ := h t ht
  exact ⟨N, fun n en m em i hi => hn n en m em i (hq _ hi)⟩

omit [IsFiniteValuation μ] in
private theorem StableWhere.union {P Q : X → Prop} (h : F.StableWhere s x P)
    (g : F.StableWhere s x Q) : F.StableWhere s x (fun C => P C ∨ Q C) := by
  intro t ht
  obtain ⟨N, hn⟩ := h t ht
  obtain ⟨M, hm⟩ := g t ht
  exact ⟨max N M, fun n en m em i hi =>
    hi.elim (hn n ((le_max_left _ _).trans en) m em i)
      (hm n ((le_max_right _ _).trans en) m em i)⟩

omit [IsFiniteValuation μ] in
/-- The open swing test is exact on every patch, including after
an arbitrary change of reports. -/
theorem swings_off_iff {b : X →σ Y} {V : Y} {t : ℝ} {N : ℕ} :
    b (F.swings s t N) ⊓ V = ⊥ ↔
      ∀ n ≥ N, ∀ m ≥ n, ∀ a, b ((F.atTime m).cell a) ⊓ V ≠ ⊥ →
        |(F.atTime m).quote (s m) a - (F.atTime m).quote (s n) a| ≤ t := by
  constructor
  · intro dis n en m em a hit
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le en
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le em
    let n := N + i
    let m := N + i + j
    let P := F.atTime m
    have eq : P.quote (s m - s n) a = P.quote (s m) a - P.quote (s n) a := by
      unfold Observation.quote
      rw [← SignedLayer.integralOnL_apply, map_sub, sub_div]
      rfl
    by_contra! gt
    have le : P.cell a ≤ F.swings s t N := by
      unfold swings
      apply le_trans _ (le_σSup _ i)
      apply le_trans _ (le_σSup _ j)
      exact P.cell_le_large _ _ a (eq.symm ▸ gt)
    exact hit (bot_unique ((inf_le_inf_right _ (b.monotone le)).trans dis.le))
  intro hn
  rw [swings, b.map_σSup, SigmaFrame.σSup_inf_eq]
  apply bot_unique
  apply σSup_le
  intro i
  rw [b.map_σSup, SigmaFrame.σSup_inf_eq]
  apply σSup_le
  intro j
  let n := N + i
  let m := N + i + j
  let P := F.atTime m
  let I := Finset.univ.filter fun a => t < |P.quote (s m - s n) a|
  have map (J : Finset P.Index) : b (J.sup P.cell) = J.sup (fun a => b (P.cell a)) := by
    classical
    induction J using Finset.induction_on with
    | empty => simp
    | insert a J _ ih =>
      rw [Finset.sup_insert, b.map_sup, ih, Finset.sup_insert]
  change b (I.sup P.cell) ⊓ V ≤ ⊥
  rw [map]
  apply Disjoint.le_bot
  apply Finset.disjoint_sup_left.mpr
  intro a ha
  apply disjoint_iff.mpr
  by_contra hi
  have gt : t < |P.quote (s m - s n) a| := (Finset.mem_filter.mp ha).2
  have eq : P.quote (s m - s n) a = P.quote (s m) a - P.quote (s n) a := by
    unfold Observation.quote
    rw [← SignedLayer.integralOnL_apply, map_sub, sub_div]
    rfl
  rw [eq] at gt
  exact gt.not_ge (hn n (Nat.le_add_right _ _) m (Nat.le_add_right _ _) a hi)

omit [IsFiniteValuation μ] in
/-- The same deadlines bound the swings of the original sequence. -/
theorem StableOn.no_swings {b : X →σ Y} {V : Y} (h : F.StableOn s x b V) :
    TailLaw.On (fun k => F.swings s (1 / (k + 1 : ℝ))) b V := by
  intro k
  let t := 1 / (k + 1 : ℝ)
  obtain ⟨N, hn⟩ := h (t / 2) (by unfold t; positivity)
  refine ⟨N, swings_off_iff.mpr ?_⟩
  intro n en m em a hi
  have u := hn n en m em a hi
  have v := hn m (en.trans em) m le_rfl a hi
  rw [abs_sub_comm] at u
  exact (abs_sub_le _ _ _).trans ((add_lt_add v u).le.trans (add_halves t).le)

omit [IsFiniteValuation μ] in
theorem remove_divergence_of_cover {b : X →σ Y} {V : ℕ → Y} (cover : σSup V = ⊤)
    (stable : ∀ i, F.StableOn s x b (V i)) :
    SigmaSublocale.pullback b (F.divergence s) = ⊥ :=
  TailLaw.remove_of_cover cover (fun i => (stable i).no_swings)

variable (fit : IsFitted X)

/-- The old exception opens are common to all processes and tolerances.
Each refined patch is their clopen complement. -/
theorem common_cover {G : ℕ → ObservationFiltration μ}
    {a : ℕ → ℕ → L¹ₗ μ} {y : ℕ → L¹ₗ μ} (h : ∀ j, (G j).AlmostUniformly (a j) (y j)) :
    ∃ (f : 𝓛₊ X) (hf : f ≤ 1) (U : ℕ → X) (V : ℕ → Space fit (boundedPrice μ f hf)),
      Antitone U ∧ Monotone V ∧ σSup V = ⊤ ∧
      (∀ n, IsCompl (base fit (boundedPrice μ f hf) (U n)) (V n) ∧
        (μ (U n)).toReal < 1 / (n + 1 : ℝ)) ∧
      ∀ j, (∀ n, (G j).StableOn (a j) (y j) (base fit (boundedPrice μ f hf)) (V n)) ∧
        SigmaSublocale.pullback (base fit (boundedPrice μ f hf)) ((G j).divergence (a j)) = ⊥ := by
  let P := fun (j : ℕ) (U : X) =>
    (G j).StableWhere (a j) (y j) (fun C => ¬ C ≤ U)
  have meet (A B : X) (ha : ∀ j, P j A) (hb : ∀ j, P j B) : ∀ j, P j (A ⊓ B) := by
    intro j
    refine ((ha j).union (hb j)).mono ?_
    intro C e
    exact or_iff_not_imp_left.mpr (fun g l => e (le_inf (not_not.mp g) l))
  have small (ε : ℝ) (he : 0 < ε) : ∃ U, (μ U).toReal < ε ∧ ∀ j, P j U := by
    obtain ⟨U, cheap, good⟩ := small_union (μ := μ) he P h
    refine ⟨U, cheap, fun j => ?_⟩
    obtain ⟨W, le, ok⟩ := good j
    exact ok.mono fun _ g l => g (l.trans le)
  obtain ⟨f, hf, U, V, anti, mono, cover, good⟩ := bounded_cover fit meet small
  refine ⟨f, hf, U, V, anti, mono, cover, fun n => ⟨(good n).1, (good n).2.1⟩, fun j => ?_⟩
  have st (n) : (G j).StableOn (a j) (y j) (base fit (boundedPrice μ f hf)) (V n) :=
    ((good n).2.2 j).mono fun _ g l => g
      (((good n).1.disjoint.mono_left ((base fit _).monotone l)).eq_bot)
  exact ⟨st, remove_divergence_of_cover cover st⟩

/-- Each martingale can have its own L¹ bound. One bounded real readout
suffices for the whole countable family. -/
theorem martingales_local {G : ℕ → ObservationFiltration μ}
    {a : ℕ → ℕ → L¹ₗ μ} {B : ℕ → ℝ}
    (h : ∀ j, (G j).Martingale (a j)) (hb : ∀ j n, ‖a j n‖ ≤ B j) :
    ∃ (y : ℕ → L¹ₗ μ) (f : 𝓛₊ X) (hf : f ≤ 1) (V : ℕ → Space fit (boundedPrice μ f hf)),
      Monotone V ∧ σSup V = ⊤ ∧ (∀ n, IsComplemented (V n)) ∧
      ∀ j, ‖y j‖ ≤ B j ∧ (G j).condExp (y j) = y j ∧
        (∀ n, (G j).StableOn (a j) (y j) (base fit (boundedPrice μ f hf)) (V n)) ∧
        SigmaSublocale.pullback (base fit (boundedPrice μ f hf)) ((G j).divergence (a j)) = ⊥ := by
  choose y bound fix good using fun j => (h j).almost_sure (hb j)
  obtain ⟨f, hf, _, V, _, m, c, d, ok⟩ := common_cover fit good
  exact ⟨y, f, hf, V, m, c, fun n => ⟨_, (d n).1.symm⟩,
    fun j => ⟨bound j, fix j, ok j⟩⟩

theorem Martingale.remove_divergence (hs : F.Martingale s) {B : ℝ} (hb : ∀ n, ‖s n‖ ≤ B) :
    ∃ (f : 𝓛₊ X) (hf : f ≤ 1),
      SigmaSublocale.pullback (base fit (boundedPrice μ f hf)) (F.divergence s) = ⊥ :=
  (null_iff_bounded_price fit _).mp (hs.outerSub_divergence hb)

end
end LocaleLean.Integration.ObservationFiltration
