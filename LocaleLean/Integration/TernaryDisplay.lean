/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.MeasuredCut
import LocaleLean.Integration.TernaryPrice

/-! # Exact ternary display of a sequence of decisions

For clopen inputs, the ternary tail is continuous. Any report family
reads it exactly when the family contains both readings of every
digit. The proof works in the σ-frame, including the converse about
all tests of the displayed real.
-/

open scoped LocaleIntegral
namespace LocaleLean.Integration.Conditioning.Ternary
open SigmaValuation SigmaCompleteLattice LowerFunction Reals ReportFamily
open SigmaSublocale (IsFitted)
noncomputable section
universe u v
variable {X : Type u} [SigmaFrame X] (U : ℕ → X)

private theorem digit_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

theorem digit_cut (i : ℕ) (q : ℚ) :
    (tail U i).above q = (tail U (i+1)).above q ⊔
      U i ⊓ (tail U (i+1)).above (q - 2 * scale (i+1)) := by
  rw [unfold_tail, add_step_above]

/-- Once the unexamined tail is shorter than the gap, a finite
prefix separates the two cuts. -/
theorem separates (dec : ∀ i, IsComplemented (U i)) (k i : ℕ)
    (p q : ℚ) (lt : scale (i + k) < q - p) :
    SigmaSublocale.WellInside ((tail U i).above q) ((tail U i).above p) := by
  induction k generalizing i p q with
  | zero =>
    rcases lt_or_ge p 0 with neg | nonneg
    · exact ⟨⊥, inf_bot_eq _, by rw [(tail U i).negative _ neg, top_sup_eq]⟩
    have h : scale i ≤ q := lt.le.trans (sub_le_self _ nonneg)
    exact ⟨⊤, by rw [upper _ _ h, bot_inf_eq], sup_top_eq _⟩
  | succ k ih =>
    let c := 2 * scale (i+1)
    let F := (tail U (i+1)).above
    have sep : scale (i+1+k) < q - p := by rwa [show i+1+k = i+(k+1) by omega]
    obtain ⟨R, r, rt⟩ := ih (i+1) p q sep
    obtain ⟨T, t, tt⟩ := ih (i+1) (p-c) (q-c) (by linarith only [sep])
    obtain ⟨K, d⟩ := dec i
    have anti : F q ≤ F (q-c) :=
      (tail _ _).antitone (sub_le_self _ (mul_nonneg (by norm_num) (digit_pos _).le))
    rw [digit_cut U i q, digit_cut U i p]
    change SigmaSublocale.WellInside (F q ⊔ U i ⊓ F (q-c)) (F p ⊔ U i ⊓ F (p-c))
    refine ⟨K ⊓ R ⊔ U i ⊓ T, ?_, ?_⟩
    · apply Disjoint.eq_bot
      apply Disjoint.sup_left
      · exact (disjoint_iff.mpr r).mono_right inf_le_right |>.sup_right
          ((disjoint_iff.mpr t).mono anti inf_le_right)
      exact (d.disjoint.mono inf_le_left inf_le_left).sup_right
        ((disjoint_iff.mpr t).mono inf_le_right inf_le_right)
    apply top_unique
    rw [← d.sup_eq_top]
    refine sup_le ?_ ?_
    · conv_lhs => rw [← inf_top_eq (U i), ← tt, inf_sup_left]
      exact sup_le_sup le_sup_right le_sup_right
    conv_lhs => rw [← inf_top_eq K, ← rt, inf_sup_left]
    exact sup_le_sup (inf_le_right.trans le_sup_left) le_sup_left

theorem continuous (dec : ∀ i, IsComplemented (U i)) :
    ∃ F : NonnegFunction X, F.toLower = tail U 0 := by
  apply (exists_toLower_iff _).mpr
  constructor
  · intro p q lt
    obtain ⟨k, small⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr lt) (by norm_num : (3⁻¹ : ℚ) < 1)
    exact separates U dec k 0 p q (by simpa [scale] using small)
  refine ⟨fun n => if n = 0 then ⊥ else ⊤, top_unique ?_, fun n => ?_⟩
  · exact le_trans (by simp : (⊤ : X) ≤ if (1 : ℕ) = 0 then ⊥ else ⊤)
      (le_σSup (fun n : ℕ => if n = 0 then ⊥ else ⊤) 1)
  dsimp only
  split
  · exact inf_bot_eq _
  next ne =>
    have ge : (1 : ℚ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ne
    rw [upper _ _ (by simpa [scale] using ge), bot_inf_eq]

private def read (S : Set X) (f : 𝓛₊ X) : Prop :=
  (∀ q, f.above q ∈ S) ∧ ∀ p q : ℚ, p < q →
    ∃ R ∈ S, f.above q ⊓ R = ⊥ ∧ f.above p ⊔ R = ⊤

private theorem read_next {Y : Type v} [SigmaFrame Y] {b : Y →σ X} {S : Set X}
    (s : ReportFamily b S) (i : ℕ) (r : read S (tail U i)) :
    U i ∈ twoSided S ∧ read S (tail U (i+1)) := by
  let c := 2 * scale (i+1)
  let F := (tail U i).above
  let G := (tail U (i+1)).above
  have gap_lt : scale (i+1) < c := by unfold c; linarith [digit_pos (i+1)]
  obtain ⟨q, lo, hi⟩ := exists_between gap_lt
  obtain ⟨K, k, bot, top⟩ := r.2 _ _ lo
  rw [gap U _ lo.le hi] at bot
  rw [gap U _ le_rfl gap_lt] at top
  have u : U i ∈ S := by rw [← gap U _ le_rfl gap_lt]; exact r.1 _
  have d := IsCompl.of_eq bot top
  have split (p : ℚ) : G p = K ⊓ F p ⊔ U i ⊓ F (p+c) := by
    have off : K ⊓ F p = K ⊓ G p := by
      unfold F G
      rw [digit_cut U i p, inf_sup_left, ← inf_assoc, d.symm.inf_eq_bot,
        bot_inf_eq, sup_bot_eq]
    have on : U i ⊓ F (p+c) = U i ⊓ G p := by
      have anti : G (p+c) ≤ G p :=
        (tail _ _).antitone (le_add_of_nonneg_right (mul_nonneg (by norm_num) (digit_pos _).le))
      rw [show F (p+c) = G (p+c) ⊔ U i ⊓ G p from
        (digit_cut U i (p+c)).trans (by unfold G c; rw [add_sub_cancel_right])]
      rw [inf_sup_left, ← inf_assoc, inf_idem, sup_eq_right.mpr (inf_le_inf_left _ anti)]
    rw [off, on, ← inf_sup_right, sup_comm K, top, top_inf_eq]
  refine ⟨⟨u, K, k, d⟩, fun p => ?_, fun p q lt => ?_⟩
  · change G p ∈ S
    rw [split]
    exact s.sup (s.inf k (r.1 _)) (s.inf u (r.1 _))
  obtain ⟨R, hr, off, full⟩ := r.2 _ _ lt
  obtain ⟨T, ht, off', full'⟩ := r.2 _ _ (add_lt_add_left lt c)
  refine ⟨_, s.sup (s.inf k hr) (s.inf u ht), ?_, ?_⟩
  · change G q ⊓ (K ⊓ R ⊔ U i ⊓ T) = _
    rw [split]
    exact Disjoint.eq_bot (((disjoint_iff.mpr off).mono inf_le_right inf_le_right |>.sup_right
      (d.symm.disjoint.mono inf_le_left inf_le_left)).sup_left
        ((d.disjoint.mono inf_le_left inf_le_left).sup_right
          ((disjoint_iff.mpr off').mono inf_le_right inf_le_right)))
  change G p ⊔ _ = _
  rw [split]
  apply top_unique
  rw [← top]
  apply sup_le
  · conv_lhs => rw [← inf_top_eq (U i), ← full', inf_sup_left]
    exact sup_le_sup le_sup_right le_sup_right
  conv_lhs => rw [← inf_top_eq K, ← full, inf_sup_left]
  exact sup_le_sup le_sup_left le_sup_left

theorem reads_digits {Y : Type v} [SigmaFrame Y] {b : Y →σ X} {S : Set X}
    (s : ReportFamily b S) (F : NonnegFunction X) (eq : F.toLower = tail U 0)
    (h : ∀ W, F.toC W ∈ S) (i : ℕ) : U i ∈ twoSided S := by
  have r (n) : read S (tail U n) := by
    induction n with
    | zero =>
      rw [← eq]
      refine ⟨fun q => h (upperRay q), fun p q lt => ⟨_, h (lowerRay q), ?_, ?_⟩⟩
      · rw [NonnegFunction.toLower_above, ← F.toC.map_inf,
          upperRay_inf_lowerRay_of_le le_rfl, F.toC.map_bot]
      rw [NonnegFunction.toLower_above, ← F.toC.map_sup,
        upperRay_sup_lowerRay_of_lt lt, F.toC.map_top]
    | succ n ih => exact (read_next U s n ih).2
  exact (read_next U s i (r i)).1

theorem tail_map {Y : Type u} [SigmaFrame Y] (b : X →σ Y) (n : ℕ) :
    (tail U n).pullback b = tail (fun i => b (U i)) n := by
  have block_map (k j : ℕ) :
      (block U j k).pullback b = block (fun i => b (U i)) j k := by
    induction k generalizing j with
    | zero => rw [block, block, pullback_zero]
    | succ k ih =>
      rw [block, block, pullback_add, ih]
      congr 1
      ext q
      rw [pullback_above, step_above, step_above]
      split_ifs <;> simp
  rw [tail, tail, pullback_supSeq]
  exact congrArg supSeq (funext fun k => block_map k n)

theorem reads_of_digits {Y : Type u} [SigmaFrame Y] (b : Y →σ X) (inj : Function.Injective b)
    (F : NonnegFunction X) (eq : F.toLower = tail U 0)
    (h : ∀ i, U i ∈ twoSided (Set.range b)) (W : Reals) : F.toC W ∈ Set.range b := by
  have ex (i) : ∃ V : Y, b V = U i ∧ IsComplemented V := by
    obtain ⟨⟨V, e⟩, _, ⟨R, rfl⟩, c⟩ := h i
    exact ⟨V, e, R, lift_compl inj (e.symm ▸ c)⟩
  choose V v dec using ex
  obtain ⟨G, he⟩ := continuous V dec
  let g : NonnegFunction X := ⟨_, lift_nonneg b G⟩
  have same : g = F := by
    apply NonnegFunction.lowerEmbedding.injective
    change G.toLower.pullback b = F.toLower
    rw [eq, he, tail_map V, funext v]
  exact ⟨G.toC W, congrArg (fun p : NonnegFunction X => p.toC W) same⟩

variable {μ : SigmaValuation X} [IsFiniteValuation μ] (fit : IsFitted X)
local notation "H" => Hull μ fit
local notation "J" => embed μ fit

/-- A single unit price with exactly the power of a sequence of
specified decisions, tested against every report family. -/
theorem exact_display (D : ℕ → H) :
    ∃ x, UnitPrice fit x ∧ ∀ S, ReportFamily J S →
      (priceReports fit (fun _ : Unit => x) ⊆ S ↔ ∀ i, D i ∈ twoSided S) := by
  obtain ⟨F, eq⟩ := continuous D fun i => (hull_boolean fit).exists_isCompl (D i)
  have bound : F.toLower ≤ 1 := eq.le.trans (bounded D)
  have fin : LayerIntegrable (mass μ fit) F.toC := by
    rw [LayerIntegrable, abs_nonnegFunction]
    exact ne_top_of_le_ne_top (by rw [layerIntegral_one]; exact (mass μ fit).measure_ne_top _)
      (layerIntegral_mono _ bound)
  obtain ⟨x, e, _⟩ := (exists_price_iff fit _).mpr fin
  refine ⟨x, ⟨F, bound, e⟩, fun S s => ⟨fun read => reads_digits D s F eq ?_, fun h => ?_⟩⟩
  · intro W
    rw [← e]
    exact read (Test.read () W)
  apply priceReports_le fit s
  intro _ W
  rw [e]
  obtain ⟨Y, _, b, inj, rfl⟩ := report_range fit s
  exact reads_of_digits D b inj F eq h W

/-- A countable family of prices, including signed or unbounded
prices, can be replaced by a sequence of binary questions. -/
theorem as_decisions {ι : Type v} [Countable ι] (x : ι → L¹ₗ μ) :
    ∃ D : ℕ → H, ∀ S, ReportFamily J S →
      (priceReports fit x ⊆ S ↔ ∀ i, D i ∈ twoSided S) := by
  classical
  let W (p : RealGen) := gen p.1 p.2
  have pieces (i : ι) (p : RealGen) :
      ∃ f : ℕ → H, (∀ n, f n ∈ twoSided (Set.range (price fit (x i)))) ∧
        σSup f = price fit (x i) (W p) :=
    decisions_of_continuous fit _ _
  choose f ok eq using pieces
  let I := Unit ⊕ (ι × RealGen × ℕ)
  let test : I → H := Sum.elim (fun _ => ⊥) (fun t => f t.1 t.2.1 t.2.2)
  obtain ⟨e, onto⟩ := exists_surjective_nat I
  refine ⟨test ∘ e, fun S s => ?_⟩
  have z : (⊥ : H) ∈ S := by rw [← (J).map_bot]; exact s.old _
  constructor
  · intro sub n
    change test (e n) ∈ _
    rcases (e n) with _ | ⟨i,p,k⟩
    · exact ⟨z, ⊤, by rw [← (J).map_top]; exact s.old _, isCompl_bot_top⟩
    obtain ⟨⟨V, a⟩, _, ⟨T, rfl⟩, c⟩ := ok i p k
    have first : f i p k ∈ S := by rw [← a]; exact sub (Test.read i V)
    exact ⟨first, _, sub (Test.read i T), c⟩
  intro read
  have basis (i : ι) (p : RealGen) : price fit (x i) (W p) ∈ S := by
    rw [← eq i p]
    apply s.join
    intro k
    obtain ⟨n, hw⟩ := onto (.inr (i,p,k))
    have m : test (e n) ∈ S := (read n).1
    rw [hw] at m
    exact m
  apply priceReports_le fit s
  intro i V
  rw [eq_σiSup_gen_le V, SigmaFrameHom.map_σiSup]
  apply s.join
  intro n
  split
  next p _ =>
    dsimp only
    split
    · exact basis i p
    rw [SigmaFrameHom.map_bot]
    exact z
  exact z

/-- Exact equality of the acquired observers, with no additional
decisions about the old opens. -/
theorem one_price {ι : Type v} [Countable ι] (x : ι → L¹ₗ μ) :
    ∃ y, UnitPrice fit y ∧ priceReports fit (fun _ : Unit => y) = priceReports fit x := by
  obtain ⟨D, e⟩ := as_decisions fit x
  obtain ⟨y, unit, t⟩ := exact_display fit D
  have a := (priceReports_refinement fit x).family fit
  have b := (priceReports_refinement fit (fun _ : Unit => y)).family fit
  exact ⟨y, unit, le_antisymm ((t _ a).mpr ((e _ a).mp le_rfl))
    ((e _ b).mpr ((t _ b).mp le_rfl))⟩

end
end LocaleLean.Integration.Conditioning.Ternary
