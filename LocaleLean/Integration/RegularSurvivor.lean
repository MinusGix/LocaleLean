/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RegularAvoidance
import LocaleLean.Integration.NullAtoms

/-! # A closed survivor for countably many regular regions

At each stage enlarge the removed part to meet an upward demand.
In the clopen application this means hitting a relative open by a
cheap clopen. The remaining budget protects one old
strict inequality for the whole tail. The two lists of requirements
can be enumerated independently.
-/

open Order SigmaCompleteLattice SigmaValuation SigmaSublocale LocaleLean.Integration
open scoped ENNReal
noncomputable section
namespace SigmaValuation.RegularAvoidance
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X} [μ.IsFiniteValuation]
  (f : Random.IsFaithful μ) (g : ClopenGenerated X)
  (a : ∀ Y : SigmaSublocale X, ¬ IsAtom Y) (b : SigmaFrame.HasCountableBasis X)
local notation "L" => SigmaSublocale X
local notation "D" => (fun u : X => clearCongr (SigmaIdeal.principal u))

private structure Stage (μ : SigmaValuation X) (H : X → Prop) where
  v : X
  good : H v
  limit : ℝ
  room : (μ v).toReal < limit

section
variable (H : X → Prop) (P : ℕ → X → Prop)
  (dense : ∀ i v, H v → ∀ r : ℝ, (μ v).toReal < r →
    ∃ w, v ≤ w ∧ H w ∧ (μ w).toReal < r ∧ P i w)
  (up : ∀ i, IsUpperSet {v | P i v})
include f g dense

private theorem next {R : L} (k : ￢￢R = R) (x : X) (i : ℕ) (s : Stage μ H) :
    ∃ t : Stage μ H, s.v ≤ t.v ∧ t.limit < s.limit ∧ P i t.v ∧
      (¬ R ⊓ openSub x ≤ openSub s.v →
        t.limit < (μ.outerSub (openSub s.v ⊔ R ⊓ openSub x)).toReal) := by
  let v := s.v
  let T := openSub v ⊔ R ⊓ openSub x
  have room : ∃ r, (μ v).toReal < r ∧ r < s.limit ∧
      (¬ R ⊓ openSub x ≤ openSub v → r < (μ.outerSub T).toReal) := by
    by_cases h : R ⊓ openSub x ≤ openSub v
    · obtain ⟨r,p,l⟩ := exists_between s.room
      exact ⟨r,p,l,fun n => (n h).elim⟩
    have fin := ne_top_of_le_ne_top (μ.measure_ne_top _) (μ.outerSub_le_top T)
    have e := (ENNReal.toReal_lt_toReal (μ.measure_ne_top _) fin).mpr (gap f g k v x h)
    obtain ⟨r,p,l⟩ := exists_between (lt_min s.room e)
    refine ⟨r,p,(lt_min_iff.mp l).1,fun _ => (lt_min_iff.mp l).2⟩
  obtain ⟨r,p,l,d⟩ := room
  obtain ⟨w,b,h,c,q⟩ := dense i _ s.good r p
  exact ⟨⟨w,h,r,c⟩,b,l,q,d⟩

include up

/-- Meet countably many upward demands. Each regular cut swallowed
at the limit was already swallowed at a stage satisfying H. -/
theorem build (R : ℕ → L) (k : ∀ i, ￢￢(R i) = R i) (x : ℕ → X)
    (u : X) (n : u ≠ ⊤) (init : H u) :
    ∃ v, v ≠ ⊤ ∧ (∀ i, P i v) ∧
      ∀ i, R i ⊓ openSub (x i) ≤ openSub v →
        ∃ w, H w ∧ R i ⊓ openSub (x i) ≤ openSub w ∧ w ≤ v := by
  have small : (μ u).toReal < (μ ⊤).toReal :=
    (ENNReal.toReal_lt_toReal (μ.measure_ne_top _) (μ.measure_ne_top _)).mpr
      (lt_of_le_of_ne (μ.mono le_top) fun e => n (f _ _ le_top e))
  let start : Stage μ H := ⟨u,init,(μ ⊤).toReal,small⟩
  choose step h using fun i => next f g H P dense (k i) (x i) i
  let q : ℕ → Stage μ H := Nat.rec start step
  let W (i : ℕ) := (q i).v
  let v := σSup W
  have m : Monotone W := monotone_nat_of_le_succ fun i => (h i (q i)).1
  have d : Antitone (fun i => (q i).limit) :=
    antitone_nat_of_succ_le fun i => (h i (q i)).2.1.le
  have bound (j : ℕ) : (μ v).toReal ≤ (q j).limit := by
    have cost : μ v ≤ ENNReal.ofReal (q j).limit := by
      rw [show v = σSup W from rfl,μ.σcontinuous m]
      refine _root_.iSup_le fun i =>
        le_trans (μ.mono (m (le_max_left i j))) ?_
      exact ((ENNReal.lt_ofReal_iff_toReal_lt (μ.measure_ne_top _)).mpr
        ((q (max i j)).room.trans_le (d (le_max_right i j)))).le
    exact ENNReal.toReal_le_of_le_ofReal (ENNReal.toReal_nonneg.trans (q j).room.le) cost
  have t : (μ v).toReal < (μ ⊤).toReal := (bound 1).trans_lt (h 0 (q 0)).2.1
  refine ⟨v,fun e => t.ne (congrArg (fun a => (μ a).toReal) e),?_,?_⟩
  · exact fun i => up i (le_σSup W (i+1)) (h i (q i)).2.2.1
  intro i z
  refine ⟨_,(q i).good,?_,le_σSup W i⟩
  by_contra l
  have e := (bound (i+1)).trans_lt ((h i (q i)).2.2.2 l)
  exact e.not_ge (ENNReal.toReal_mono (μ.measure_ne_top _)
    (μ.outerSub_le_of_le (sup_le (openSub_mono (le_σSup W i)) z)))

end

include g in
omit [μ.IsFiniteValuation] in
private theorem hit_null {y : X} (n : μ.outerSub (D y) = 0) (x : X) {r : ℝ} (p : 0 < r) :
    ∃ w : Clopen X, (μ w.elt).toReal < r ∧ (¬ x ≤ y → ¬ x ⊓ w.elt ≤ y) := by
  have l : μ.outerSub (D y) < ENNReal.ofReal r := by rw [n]; exact ENNReal.ofReal_pos.mpr p
  obtain ⟨z,h⟩ := iInf_lt_iff.mp l
  obtain ⟨q,k⟩ := iInf_lt_iff.mp h
  obtain ⟨C,e⟩ := g z
  have small (i) : (μ (C i).elt).toReal < r := ENNReal.toReal_lt_of_lt_ofReal
    ((μ.mono ((le_σSup (fun j => (C j).elt) i).trans e.le)).trans_lt k)
  by_cases v : x ≤ y
  · exact ⟨_,small 0,fun a => (a v).elim⟩
  have hit : ∃ i, ¬ x ⊓ (C i).elt ≤ y := by
    by_contra! m
    have w := σSup_le _ _ m
    rw [← SigmaFrame.inf_σSup_eq,e] at w
    exact v ((clear_open_iff _ _).mp q x w)
  obtain ⟨i,j⟩ := hit
  exact ⟨_,small i,fun _ => j⟩

include f g in
private theorem preserve_hits (R : ℕ → L) (k : ∀ i, ￢￢(R i) = R i) (x y : ℕ → X)
    (hit : ∀ i, ∀ r : ℝ, 0 < r → ∃ w : Clopen X, (μ w.elt).toReal < r ∧
      (¬ x i ≤ y i → ¬ x i ⊓ w.elt ≤ y i)) (u : X) (n : u ≠ ⊤) :
    ∃ v, v ≠ ⊤ ∧ (∀ i, ¬ x i ≤ y i → ¬ x i ⊓ v ≤ y i) ∧
      ∀ i, R i ⊓ openSub (x i) ≤ openSub v →
        ∃ c : Clopen X, R i ⊓ openSub (x i) ≤ openSub (u ⊔ c.elt) ∧ u ⊔ c.elt ≤ v := by
  let H (v : X) := ∃ c : Clopen X, v = u ⊔ c.elt
  let P (i : ℕ) (v : X) := ¬ x i ≤ y i → ¬ x i ⊓ v ≤ y i
  have dense (i v) (h : H v) (r : ℝ) (p : (μ v).toReal < r) :
      ∃ w, v ≤ w ∧ H w ∧ (μ w).toReal < r ∧ P i w := by
    obtain ⟨s,rfl⟩ := h
    obtain ⟨w,c,j⟩ := hit i _ (sub_pos.mpr p)
    refine ⟨_,le_sup_left (b := w.elt),⟨s ⊔ w,sup_assoc _ _ _⟩,?_,
      fun h z => j h ((inf_le_inf_left _ le_sup_right).trans z)⟩
    have m := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨μ.measure_ne_top _,μ.measure_ne_top _⟩)
        (μ.map_sup (u ⊔ s.elt) w.elt)
    rw [ENNReal.toReal_add (μ.measure_ne_top _) (μ.measure_ne_top _)] at m
    exact m.trans_lt (by linarith)
  have up (i) : IsUpperSet {v | P i v} :=
    fun _ _ l t h z => t h ((inf_le_inf_left _ l).trans z)
  obtain ⟨v,m,p,d⟩ := build f g H P dense up R k x u n ⟨⊥,by simp⟩
  refine ⟨v,m,p,fun i z => ?_⟩
  obtain ⟨_,⟨c,rfl⟩,l,q⟩ := d i z
  exact ⟨c,l,q⟩

include f g a in
theorem preserve (R : ℕ → L) (k : ∀ i, ￢￢(R i) = R i) (x y : ℕ → X)
    (u : X) (n : u ≠ ⊤) :
    ∃ v, v ≠ ⊤ ∧ (∀ i, ¬ x i ≤ y i → ¬ x i ⊓ v ≤ y i) ∧
      ∀ i, R i ⊓ openSub (x i) ≤ openSub v →
        ∃ c : Clopen X, R i ⊓ openSub (x i) ≤ openSub (u ⊔ c.elt) ∧ u ⊔ c.elt ≤ v :=
  preserve_hits f g R k x y (fun _ _ p => small_hit f g a _ _ p) u n

include f g b

theorem survivor_of_null {K : L} (z : μ.outerSub K = 0) (c : HasCountableSubcover K)
    (R : ℕ → L) (k : ∀ i, ￢￢(R i) = R i)
    (u : X) (n : u ≠ ⊤) (d : ∀ i, D u ≤ R i) :
    ∃ v, v ≠ ⊤ ∧ K ≤ openSub v ∧ ∀ i, D v ≤ R i := by
  obtain ⟨U,rfl⟩ := clear_sequence c b
  have cost (i) : μ.outerSub (D (U i)) = 0 :=
    μ.nullPieces_lower (_root_.le_iSup (fun j => D (U j)) i) z
  obtain ⟨B,h⟩ := b
  obtain ⟨v,l,m,t⟩ := preserve_hits f g (fun i => R i.unpair.1) (fun i => k _)
    (fun i => B i.unpair.2) (fun i => U i.unpair.1)
    (fun i _ p => hit_null g (cost i.unpair.1) _ p) u n
  refine ⟨v,l,_root_.iSup_le fun i => (clear_open_iff _ _).mpr ?_,
    fun i => (clear_iff _ _).mpr ?_⟩
  · intro x e
    apply h
    intro j z
    by_contra w
    have p : ¬ B j ≤ U i → ¬ B j ⊓ v ≤ U i := by
      simpa only [Nat.unpair_pair] using m (Nat.pair i j)
    exact p w ((inf_le_inf_right _ z).trans e)
  intro x e
  apply h
  intro j z
  have p := t (Nat.pair i j)
  simp only [Nat.unpair_pair] at p
  obtain ⟨w,q,r⟩ := p ((inf_le_inf_left _ (openSub_mono z)).trans e)
  exact ((clear_iff _ _).mp (clear_extend (d i) ⟨_,w.isCompl'⟩) _ q).trans r

/-- No nonempty countable meet of regular regions can be contained
in a null region admitting countable subcovers. -/
theorem disjoint_of_null {K : L} (z : μ.outerSub K = 0) (c : HasCountableSubcover K)
    (R : ℕ → L) (k : ∀ i, ￢￢(R i) = R i) (l : (⨅ i, R i) ≤ K) :
    (⨅ i, R i) = ⊥ := by
  apply bot_unique
  apply le_of_clear_principal_le b
  intro u d
  rw [clear_bot_iff]
  by_contra n
  obtain ⟨v,p,e,h⟩ := survivor_of_null f g b z c R k u n (fun i => d.trans (_root_.iInf_le _ i))
  have r := (clear_open_iff _ _).mp ((_root_.le_iInf h).trans (l.trans e))
  exact p (top_unique (r ⊤ inf_le_right))

include f g a b

omit f in
theorem small_null {K : L} (c : HasCountableSubcover K) : μ.outerSub K = 0 :=
  c.mem μ.nullPieces_lower μ.nullPieces_closed
    ((μ.null_cover_iff_atoms b (Conditioning.fitted_of_clopens g)).mpr fun _ t => (a _ t).elim)

theorem survivor {K : L} (c : HasCountableSubcover K)
    (R : ℕ → L) (k : ∀ i, ￢￢(R i) = R i)
    (u : X) (n : u ≠ ⊤) (d : ∀ i, D u ≤ R i) :
    ∃ v, v ≠ ⊤ ∧ K ≤ openSub v ∧ ∀ i, D v ≤ R i :=
  survivor_of_null f g b (small_null (μ := μ) g a b c) c R k u n d

/-- No nonempty countable meet of regular regions can be contained
in a region admitting countable subcovers. -/
theorem disjoint_classes {K : L} (c : HasCountableSubcover K)
    (R : ℕ → L) (k : ∀ i, ￢￢(R i) = R i) (l : (⨅ i, R i) ≤ K) :
    (⨅ i, R i) = ⊥ :=
  disjoint_of_null f g b (small_null (μ := μ) g a b c) c R k l

theorem pair {K R S : L} (c : HasCountableSubcover K)
    (r : ￢￢R = R) (s : ￢￢S = S) (l : R ⊓ S ≤ K) : R ⊓ S = ⊥ := by
  let T : ℕ → L := fun n => if n = 0 then R else S
  have e : (⨅ i, T i) = R ⊓ S := le_antisymm
    (le_inf (_root_.iInf_le T 0) (_root_.iInf_le T 1))
    (_root_.le_iInf fun i => by unfold T; split <;> [exact inf_le_left; exact inf_le_right])
  rw [← e]
  apply disjoint_classes f g a b c T _ (e.le.trans l)
  intro i
  unfold T
  split <;> assumption

end SigmaValuation.RegularAvoidance
end
