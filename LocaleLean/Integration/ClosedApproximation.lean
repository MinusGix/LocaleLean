/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.RegularReports
import LocaleLean.Integration.DetectNull

/-! # Closed approximation preserving countably many dense opens

Inside an event D choose a relatively closed part of arbitrarily
close mass. A specified sequence of old opens dense on D remains
dense there. The simultaneous conclusion needs the countable basis.
-/

open scoped ENNReal symmDiff
namespace LocaleLean.Integration.EventTask
open SigmaCompleteLattice SigmaValuation ReportFamily Conditioning TailLaw
open SigmaSublocale (IsFitted openSub)
noncomputable section
universe u
variable {X : Type u} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]
  {fit : IsFitted X}
local notation "H" => Hull μ fit
local notation "J" => embed μ fit
local notation "M" => mass μ fit
local notation "O" => Set.range J

/-- There are old decisions with arbitrarily small error on A
whose negative answers solve P on the complement of A. -/
def PredictsFor (A : Clopen H) (P : LowerSet H) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K, Known O K ∧ (M (A ∆ K).elt).toReal < δ ∧ A.compl ⊓ K.compl ∈ P

namespace ClosedApproximation

private def weight (A : H) := (M A).toReal

private theorem mono : Monotone (weight (μ := μ) (fit := fit)) :=
  fun _ _ le => ENNReal.toReal_mono ((M).measure_ne_top _) ((M).mono le)

private theorem reflects {A D : H} (le : A ≤ D) (cost : weight D ≤ weight A) : D ≤ A := by
  have back := (ENNReal.toReal_le_toReal ((M).measure_ne_top _) ((M).measure_ne_top _)).mp cost
  exact (faithful μ fit A D le (le_antisymm ((M).mono le) back)).ge

private theorem subadd (A D : H) : weight (A ⊔ D) ≤ weight A + weight D :=
  (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(M).measure_ne_top _, (M).measure_ne_top _⟩)
    ((M).map_sup _ _)).trans ENNReal.toReal_add_le

private structure Stage (A : H) where
  bit : Clopen H
  old : Known O bit
  limit : ℝ
  room : weight (A ⊔ bit.elt) < limit


private theorem advance (A : Clopen H) (s : Stage A.elt) (T : H)
    {P : LowerSet H} (available : PredictsFor A P) {δ : ℝ} (pos : 0 < δ) :
    ∃ t : Stage A.elt, s.bit.elt ≤ t.bit.elt ∧ t.limit < s.limit ∧
      (∃ E, weight E < δ ∧ A.elt ≤ t.bit.elt ⊔ E) ∧
      (¬ T ≤ A.elt ⊔ s.bit.elt → t.limit < weight (A.elt ⊔ s.bit.elt ⊔ T)) ∧
      A.compl ⊓ t.bit.compl ∈ P := by
  let W := A.elt ⊔ s.bit.elt
  obtain ⟨r, above, below, protect⟩ : ∃ r, weight W < r ∧ r < s.limit ∧
      (¬ T ≤ W → r < weight (W ⊔ T)) := by
    by_cases le : T ≤ W
    · obtain ⟨r, a, d⟩ := exists_between s.room
      exact ⟨r, a, d, fun h => (h le).elim⟩
    have gap : weight W < weight (W ⊔ T) := lt_of_not_ge
      (fun bad => le (le_sup_right.trans (reflects le_sup_left bad)))
    obtain ⟨r, h, hi⟩ := exists_between (lt_min s.room gap)
    exact ⟨_, h, (lt_min_iff.mp hi).1, fun _ => (lt_min_iff.mp hi).2⟩
  obtain ⟨K, known, cheap, ok⟩ := available _ (lt_min pos (sub_pos.mpr above))
  have small : weight (A ∆ K).elt < min δ (r - weight W) := cheap
  obtain ⟨cost, margin⟩ := lt_min_iff.mp small
  have a : A.elt ≤ K.elt ⊔ (A ∆ K).elt :=
    (symmDiff_le_iff.mp (le_refl (A ∆ K))).1
  have k : K.elt ≤ A.elt ⊔ (A ∆ K).elt :=
    (symmDiff_le_iff.mp (le_refl (A ∆ K))).2
  have room : weight (A.elt ⊔ (s.bit ⊔ K).elt) < r := by
    change weight (A.elt ⊔ (s.bit.elt ⊔ K.elt)) < r
    rw [← sup_assoc]
    have le : W ⊔ K.elt ≤ W ⊔ (A ∆ K).elt :=
      sup_le le_sup_left (k.trans (sup_le_sup_right le_sup_left _))
    exact (mono le).trans_lt ((subadd _ _).trans_lt (by linarith only [margin]))
  exact ⟨⟨_, s.old.sup ((original fit μ).family fit) known, r, room⟩, le_sup_left, below,
    ⟨_, cost, a.trans (sup_le_sup_right le_sup_right _)⟩, protect,
    P.lower (inf_le_inf_left _ inf_le_right) ok⟩

/-- Cover A by one old open, keeping a prescribed measure bound.
If this swallows a listed test then an old decision already covers
the part of that test outside A. -/
theorem reserve (A : Clopen H) {r : ℝ} (hr : (M A.elt).toReal < r) (T : ℕ → H)
    (P : ℕ → LowerSet H) (available : ∀ n, PredictsFor A (P n)) :
    ∃ V : X, A.elt ≤ J V ∧ (M (J V)).toReal < r ∧
      (∀ F, IsCompl (J V) F → ∀ i, F ∈ P i) ∧
      ∀ i, T i ≤ J V → ∃ K, Known O K ∧ K.elt ≤ J V ∧ T i ≤ A.elt ⊔ K.elt := by
  let s : Stage A.elt := {
    bit := ⊥
    old := ⟨⟨⊥, (J).map_bot⟩, ⟨⊤, (J).map_top⟩⟩
    limit := r
    room := by
      change weight (A.elt ⊔ ⊥) < r
      rw [sup_bot_eq]
      exact hr }
  choose next h using fun i : ℕ => fun t : Stage A.elt =>
    advance A t (T i) (available i) (by positivity : 0 < 1 / ((i : ℝ) + 1))
  let f : ℕ → Stage A.elt := Nat.rec s next
  let W (n) := (f n).bit.elt
  have inc : Monotone W := monotone_nat_of_le_succ fun n => (h n (f n)).1
  have dec : Antitone (fun n => (f n).limit) :=
    antitone_nat_of_succ_le fun n => (h n (f n)).2.1.le
  have limit (n) : weight (σSup W) ≤ (f n).limit := by
    have le : M (σSup W) ≤ ENNReal.ofReal (f n).limit := by
      rw [(M).σcontinuous inc]
      apply iSup_le
      intro i
      apply (M).mono (inc (le_max_left i n)) |>.trans
      apply le_of_lt
      apply (ENNReal.lt_ofReal_iff_toReal_lt ((M).measure_ne_top _)).mpr
      exact ((mono (show W (max i n) ≤ A.elt ⊔ (f (max i n)).bit.elt from
        le_sup_right)).trans_lt (f _).room).trans_le (dec (le_max_right _ _))
    exact ENNReal.toReal_le_of_le_ofReal (ENNReal.toReal_nonneg.trans (f n).room.le) le
  obtain ⟨V, eq⟩ := ((original fit μ).family fit).join W (fun i => (f i).old.1)
  have sub : A.elt ≤ σSup W := by
    apply le_sup_left.trans (reflects (show σSup W ≤ A.elt ⊔ σSup W from le_sup_right) ?_)
    by_contra! gap
    obtain ⟨n, lt⟩ := exists_nat_one_div_lt (sub_pos.mpr gap)
    obtain ⟨E, cost, cover⟩ := (h n (f n)).2.2.1
    have a : A.elt ⊔ σSup W ≤ σSup W ⊔ E :=
      sup_le (cover.trans (sup_le_sup_right (le_σSup W (n+1)) _)) le_sup_left
    linarith only [(mono a).trans (subadd _ _), cost, lt]
  refine ⟨V, by rw [eq]; exact sub, by rw [eq]; exact (limit 1).trans_lt (h 0 s).2.1,
    ?_, ?_⟩
  · rw [eq]
    intro F c i
    have ok : A.compl ⊓ (f (i+1)).bit.compl ∈ P i := (h i (f i)).2.2.2.2
    exact (P i).lower (le_inf (A.isCompl'.Antitone c sub)
      ((f (i+1)).bit.isCompl'.Antitone c (le_σSup W (i+1)))) ok
  rw [eq]
  intro i le
  refine ⟨_, (f i).old, le_σSup W i, ?_⟩
  by_contra bad
  have a := (h i (f i)).2.2.2.1 bad
  exact a.not_ge ((mono (sup_le (sup_le sub (le_σSup W i)) le)).trans (limit (i+1)))

end ClosedApproximation

def DenseOn (b : X →σ H) (D A : H) : Prop :=
  ∀ V, b V ⊓ D ≠ ⊥ → b V ⊓ D ⊓ A ≠ ⊥

variable {D A : Hull μ fit} {U V : X}

theorem clear_le_carrier (D : H) : clearCongr (vanishing J D) ≤ carrier J D := by
  apply clearCongr_le_of_meet_iff
  intro U V e W
  change J (U ⊓ W) ⊓ D = ⊥ ↔ J (V ⊓ W) ⊓ D = ⊥
  rw [map_inf, map_inf, inf_right_comm _ (J W), carrier.rel_iff.mp e, inf_right_comm]

theorem DenseOn.clear (h : DenseOn J D (J U)) :
    clearCongr (vanishing J D) ≤ openSub U := by
  have eq (W) : W ∈ vanishing J D ↔ W ⊓ U ∈ vanishing J D := by
    change J W ⊓ D = ⊥ ↔ J (W ⊓ U) ⊓ D = ⊥
    rw [map_inf, inf_right_comm]
    exact ⟨fun e => by rw [e, bot_inf_eq], fun f =>
      Classical.byContradiction (fun ne => h W ne f)⟩
  apply clearCongr_le_of_meet_iff
  intro V W e T
  change V ⊓ U = W ⊓ U at e
  rw [eq (V ⊓ T), eq (W ⊓ T), inf_right_comm _ T, e, inf_right_comm]

theorem clear_dense (sub : clearCongr (vanishing J D) ≤ openSub U) : DenseOn J D (J U) := by
  intro V ne hit
  have t : V ⊓ U ∈ vanishing J D := by
    change J (V ⊓ U) ⊓ D = ⊥
    rw [map_inf, inf_right_comm, hit]
  have e := (clearCongr_rel_bot _ _).mpr t
  have same : (openSub U).rel (V ⊓ U) V := by
    change V ⊓ U ⊓ U = V ⊓ U
    rw [inf_assoc, inf_idem]
  exact ne ((clearCongr_rel_bot _ _).mp
    ((clearCongr (vanishing J D)).trans e (sub _ _ same)))

theorem closed_preserving_for (basis : Certification.HasBasis X) (f : ℕ → H)
    (dense : ∀ n, DenseOn J D (f n)) (c : IsCompl A D) {r : ℝ} (room : (M A).toReal < r)
    (P : ℕ → LowerSet H) (ok : ∀ i, PredictsFor (Clopen.ofIsCompl c) (P i)) :
    ∃ (U : X) (F : H), IsCompl (J U) F ∧ F ≤ D ∧ (M (J U)).toReal < r ∧
      (∀ i, F ∈ P i) ∧ ∀ n, DenseOn J F (f n) := by
  obtain ⟨B, detect⟩ := basis
  let tests := fun i : ℕ => J (B i.unpair.1) ⊓ f i.unpair.2
  obtain ⟨U, cover, cost, good, protect⟩ :=
    ClosedApproximation.reserve (Clopen.ofIsCompl c) room tests P ok
  obtain ⟨F, pair⟩ := complemented μ fit U
  have fd : F ≤ D := c.Antitone pair cover
  refine ⟨U, F, pair, fd, cost, good F pair, fun n V hit miss => ?_⟩
  obtain ⟨i, sub, nz⟩ := basis_hit_sub J detect hit
  have incl : J (B i) ⊓ f n ≤ J U := by
    apply pair.symm.disjoint_left_iff.mp
    rw [disjoint_iff, inf_right_comm]
    exact bot_unique ((inf_le_inf_right _ (inf_le_inf_right _ ((J).monotone sub))).trans miss.le)
  obtain ⟨K, old, le, save⟩ := protect (Nat.pair i n) (by simpa [tests] using incl)
  simp only [tests, Nat.unpair_pair] at save
  obtain ⟨W, e⟩ := old.2
  have small : F ≤ K.compl := K.isCompl'.Antitone pair le
  have hit' : J (B i ⊓ W) ⊓ D ≠ ⊥ := by
    rw [map_inf, e]
    exact fun z => nz (bot_unique ((le_inf (le_inf inf_le_left
      (inf_le_right.trans small)) (inf_le_right.trans fd)).trans z.le))
  apply dense n _ hit'
  rw [map_inf, e]
  apply bot_unique
  have part : J (B i) ⊓ K.compl ⊓ D ⊓ f n ≤ A ⊔ K.elt :=
    (inf_le_inf_right _ (inf_le_left.trans inf_le_left)).trans save
  exact (le_inf part (le_inf (inf_le_left.trans inf_le_right)
    (inf_le_left.trans (inf_le_left.trans inf_le_right)))).trans
    (c.sup_inf K.isCompl').inf_eq_bot.le

variable [IsRegularσFrame X]

theorem closed_preserving (basis : Certification.HasBasis X) (f : ℕ → H)
    (dense : ∀ n, DenseOn J D (f n)) (c : IsCompl A D) {r : ℝ} (room : (M A).toReal < r) :
    ∃ (U : X) (F : H), IsCompl (J U) F ∧ F ≤ D ∧ (M (J U)).toReal < r ∧
      ∀ n, DenseOn J F (f n) := by
  obtain ⟨U, F, d, le, cost, _, keep⟩ := closed_preserving_for basis f dense c room
    (fun _ => ⊤) (fun _ δ pos => by
      obtain ⟨K, known, cheap⟩ := predict_old (Clopen.ofIsCompl c) pos
      exact ⟨K, known, cheap, trivial⟩)
  exact ⟨U, F, d, le, cost, keep⟩

theorem closed_preserving_ne (basis : Certification.HasBasis X) (f : ℕ → H)
    (dense : ∀ n, DenseOn J D (f n)) (ne : D ≠ ⊥) :
    ∃ (U : X) (F : H), IsCompl (J U) F ∧ F ≤ D ∧ F ≠ ⊥ ∧
      ∀ n, DenseOn J F (f n) := by
  obtain ⟨A, c⟩ := (hull_boolean fit).exists_isCompl D
  have room : (M A).toReal < (M ⊤).toReal := by
    rw [ENNReal.toReal_lt_toReal ((M).measure_ne_top _) ((M).measure_ne_top _)]
    refine lt_of_le_of_ne ((M).le_map_top _) fun eq => ne ?_
    have top := faithful μ fit _ _ le_top eq
    exact (inf_top_eq D).symm.trans (top ▸ c.inf_eq_bot)
  obtain ⟨U, F, pair, le, cost, ok⟩ := closed_preserving basis f dense c.symm room
  refine ⟨U, F, pair, le, fun e => cost.ne ?_, ok⟩
  have eq := pair.sup_eq_top
  rw [e, sup_bot_eq] at eq
  rw [eq]

end
end LocaleLean.Integration.EventTask
