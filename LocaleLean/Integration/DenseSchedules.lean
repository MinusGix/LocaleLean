/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.RemovalSize

/-! # Preserving fewer than 𝔡 many dense open conditions

When the index type cannot support a dominating family, an event
with local answers to a sequence of ideal questions has a nonzero
subevent with common answers on which all the prescribed old dense
opens stay dense. Regularity is unnecessary. This gives a lower
bound on the size of every nonempty piece of a deadline obstruction.
-/

namespace LocaleLean.Integration.EventTask
open SigmaCompleteLattice SigmaValuation Conditioning TailLaw Filter
open SigmaSublocale (IsFitted IsGDelta openSub)
noncomputable section
universe u w
variable {X B : Type u} [SigmaFrame X] [SigmaFrame B] {ι : Type w}

namespace Slow
variable {b : X →σ B} {ν : SigmaValuation B} [IsFiniteValuation ν]
  {U : ℕ → ℕ → X} {D : B}

/-- Every row has requests for arbitrarily large stages below a
single increasing bound. The stage may depend on the row. -/
theorem escape_many (small : ¬ DominatingIndex ι) (need : ι → ℕ → ℕ → ℕ → ℕ) :
    ∃ f : ℕ → ℕ, Monotone f ∧
      ∀ i n t, ∃ j, need i n t j ≤ f j := by
  let s i j := (Finset.range (j+1)).sup fun n =>
    (Finset.range (j+1)).sup fun t => need i n t j
  have ex : ∃ g, ∀ i, ¬ Dominates g (s i) := by
    by_contra! all
    exact small ⟨s, all⟩
  obtain ⟨g, out⟩ := ex
  let f j := (Finset.range (j+1)).sup g
  refine ⟨f, fun j k le => Finset.sup_le fun _ h =>
    Finset.le_sup (f := g) (Finset.range_mono (Nat.succ_le_succ le) h), fun i n t => ?_⟩
  by_contra! late
  apply out i
  apply eventually_atTop.mpr
  refine ⟨max n t, fun j le => ?_⟩
  have a : g j ≤ f j := Finset.le_sup (f := g) (Finset.mem_range.mpr (Nat.lt_succ_self _))
  refine (a.trans (late j).le).trans ?_
  exact (Finset.le_sup (f := fun t => need i n t j) (Finset.mem_range.mpr
    (Nat.lt_succ_of_le (le_of_max_le_right le)))).trans
      (Finset.le_sup (f := fun n => (Finset.range (j+1)).sup fun t => need i n t j)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_of_max_le_left le))))

/-- Extend any one subevent with common stage bounds, preserving
a small family of dense openings. -/
theorem preserve (faith : Random.IsFaithful ν) (bool : ComplementedLattice B)
    (basis : Certification.HasBasis X) (small : ¬ DominatingIndex ι)
    (up : ∀ k, Monotone (U k)) (full : ∀ k, D ≤ b (σSup (U k)))
    (A : ι → ℕ → X)
    (dense : ∀ i n V, b V ⊓ D ≠ ⊥ → b (V ⊓ A i n) ⊓ D ≠ ⊥)
    {F : B} (subF : F ≤ D) (safe : ∀ k, ∃ n, F ≤ b (U k n)) :
    ∃ E ≤ D, F ≤ E ∧ (∀ k, ∃ n, E ≤ b (U k n)) ∧
      ∀ i n V, b V ⊓ E ≠ ⊥ → b (V ⊓ A i n) ⊓ E ≠ ⊥ := by
  classical
  obtain ⟨W, detect⟩ := basis
  choose L r inside nz all using fun i => reserve faith bool up full (b (W i))
  let patch t j := W t ⊓ initial U (r t) j
  have ex (i n t j) : ∃ l, b (W t) ⊓ D ≠ ⊥ →
      W l ≤ patch t j ⊓ A i n ∧ b (W l) ⊓ D ≠ ⊥ := by
    by_cases z : b (W t) ⊓ D = ⊥
    · exact ⟨0, fun ne => (ne z).elim⟩
    have hit : b (patch t j) ⊓ D ≠ ⊥ := by
      unfold patch
      rw [b.map_inf, inf_right_comm]
      exact fun e => nz t z (bot_unique ((le_inf (inside t)
        (le_prefix fun k _ => all t k)).trans e.le))
    obtain ⟨l, ok⟩ := basis_hit_sub b detect (dense i n _ hit)
    exact ⟨l, fun _ => ok⟩
  choose need witness using ex
  obtain ⟨f, mono, reach⟩ := escape_many small need
  choose init hold using safe
  let base k := max (init k) ((Finset.range (f k + 1)).sup fun l => r l k)
  have pick (i) (V : X) : ∃ t, b (W i ⊓ V) ⊓ D ≠ ⊥ →
      W t ≤ W i ⊓ V ∧ b (W t) ⊓ D ≠ ⊥ := by
    by_cases z : b (W i ⊓ V) ⊓ D = ⊥
    · exact ⟨0, fun ne => (ne z).elim⟩
    obtain ⟨t, good⟩ := basis_hit_sub b detect z
    exact ⟨t, fun _ => good⟩
  choose t inner using pick
  obtain ⟨g, low, due⟩ := diagonal U base r t
  have bound (k) : F ≤ b (U k (g k)) := (hold k).trans
    (b.monotone (up k ((show init k ≤ base k from le_max_left _ _).trans (low k))))
  obtain ⟨E, ⟨sub, ok⟩, maxE⟩ := greatest_of_σSup faith
    (fun E => E ≤ D ∧ ∀ k, E ≤ b (U k (g k))) ⟨F, subF, bound⟩
    (fun _ h => ⟨σSup_le _ _ fun i => (h i).1, fun k => σSup_le _ _ fun i => (h i).2 k⟩)
  refine ⟨E, sub, maxE F ⟨subF, bound⟩, fun k => ⟨_, ok k⟩, ?_⟩
  intro i n V hit
  obtain ⟨m, within, meet⟩ := basis_hit_sub b detect hit
  let a := t m (initial U g m)
  have enter : b (W m ⊓ initial U g m) ⊓ D ≠ ⊥ := by
    rw [b.map_inf]
    exact fun z => meet (bot_unique ((le_inf (le_inf inf_le_left
      (inf_le_right.trans (le_prefix fun j _ => ok j))) (inf_le_right.trans sub)).trans z.le))
  obtain ⟨part, yes⟩ := inner m (initial U g m) enter
  change W a ≤ W m ⊓ initial U g m at part
  obtain ⟨j, lim⟩ := reach i n a
  let l := need i n a j
  obtain ⟨incl, live⟩ := witness i n a j yes
  have good : L l ≤ b (W a ⊓ initial U (r a) j) :=
    (inside l).trans (inf_le_left.trans (b.monotone (incl.trans inf_le_left)))
  have big : L l ≤ E := by
    refine maxE _ ⟨(inside l).trans inf_le_right, fun k => ?_⟩
    rcases lt_or_ge k j with lt | jle
    · rcases lt_or_ge k m with before | ready
      · exact good.trans (b.monotone
          (inf_le_left.trans (part.trans (inf_le_right.trans (prefix_le U g before)))))
      exact good.trans (b.monotone (inf_le_right.trans
        ((prefix_le _ _ lt).trans (up k (due m k ready)))))
    refine (all l k).trans (b.monotone (up k (le_trans ?_ (low k))))
    exact (Finset.le_sup (f := fun x => r x k)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (lim.trans (mono jle))))).trans (le_max_right _ _)
  have le : W l ≤ V ⊓ A i n := incl.trans (inf_le_inf_right _
    (inf_le_left.trans (part.trans (inf_le_left.trans within))))
  exact fun z => nz l live (bot_unique ((le_inf
    ((inside l).trans (inf_le_left.trans (b.monotone le))) big).trans z.le))

end Slow

variable {μ : SigmaValuation X} [IsFiniteValuation μ] {fit : IsFitted X}
  {Z : SigmaSublocale X} {D : Hull μ fit} {P : LowerSet (Hull μ fit)}
local notation "H" => Hull μ fit
local notation "J" => embed μ fit
local notation "M" => mass μ fit
local notation "C" => carrier J
local notation "R" => Random.ran μ
local notation "O" => obstruction J P ⊤

/-- Solve all the questions on an event while preserving density
of each of a small family of old open tests. -/
theorem dense_ideal_piece (basis : Certification.HasBasis X) (small : ¬ DominatingIndex ι)
    (A : ι → ℕ → X) (dense : ∀ i n, DenseOn J D (J (A i n))) (live : D ≠ ⊥)
    (P : ℕ → Order.Ideal H) (row : ∀ n, D ∈ saturate J (P n)) :
    ∃ E ≤ D, E ≠ ⊥ ∧ (∀ k, E ∈ P k) ∧ ∀ i n, DenseOn J E (J (A i n)) := by
  choose W cov good using row
  let U k := partialSup (W k)
  have up (k) : Monotone (U k) := partialSup_mono _
  have full (k) : D ≤ J (σSup (U k)) := by
    unfold U
    rw [← σSup_eq_σSup_partialSup]
    exact cov k
  have finite (k n) : J (U k n) ⊓ D ∈ P k := by
    unfold U
    induction n with
    | zero => rw [partialSup_zero, (J).map_bot, bot_inf_eq]; exact (P k).bot_mem
    | succ n ih =>
      rw [partialSup_succ, (J).map_sup, inf_sup_right]
      exact Order.Ideal.sup_mem (good k n) ih
  obtain ⟨F, g, sub, nz, safe⟩ := Slow.reserve (faithful μ fit) (hull_boolean fit) up full ⊤
  have hit (i n V) (ne : J V ⊓ D ≠ ⊥) : J (V ⊓ A i n) ⊓ D ≠ ⊥ := by
    rw [(J).map_inf, inf_right_comm]
    exact dense i n _ ne
  obtain ⟨E, incl, keep, ok, more⟩ := Slow.preserve (faithful μ fit) (hull_boolean fit)
    basis small up full A hit (sub.trans inf_le_right) (fun k => ⟨_, safe k⟩)
  refine ⟨E, incl, fun z => nz (by rwa [top_inf_eq]) (bot_unique (keep.trans z.le)),
    fun k => ?_, fun i n V ne => ?_⟩
  · obtain ⟨n, le⟩ := ok k
    exact (P k).lower (le_inf le incl) (finite k n)
  rw [inf_right_comm, ← (J).map_inf]
  exact more i n V ne

/-- Every nonempty small intersection of Gδ sublocales inside
the carrier of D still meets the carrier of a *good* event below D. -/
theorem meets_good_piece (basis : Certification.HasBasis X) (small : ¬ DominatingIndex ι)
    (size : GDeltaIndex μ Z ι) (le : Z ≤ C D) (live : Z ≠ ⊥)
    (P : ℕ → Order.Ideal H) (row : ∀ n, D ∈ saturate J (P n)) :
    ∃ E ≤ D, (∀ k, E ∈ P k) ∧ C E ⊓ Z ≠ ⊥ := by
  obtain ⟨G, g, eq⟩ := size
  choose A a using g
  obtain ⟨F, sub, ne, same⟩ := same_vanishing le live
  have dense (i n) : DenseOn J F (J (A i n)) :=
    same_vanishing_dense same (eq.ge.trans (inf_le_left.trans
      ((iInf_le G i).trans ((a i).le.trans (SigmaSublocale.iInf_le _ n)))))
  obtain ⟨E, inside, nz, ok, keep⟩ := dense_ideal_piece basis small A dense ne P
    (fun n => saturate_lower J (P n).lower sub (row n))
  refine ⟨E, inside.trans sub, ok, fun z => clear_ne_bot J nz (bot_unique
    ((le_inf (clear_le_carrier E) ?_).trans z.le))⟩
  rw [← eq]
  refine le_inf (le_iInf fun i => ?_) ((clear_le_carrier E).trans (eventOf.carrier_le_ran E))
  rw [a]
  exact SigmaSublocale.le_iInf _ _ fun n => (keep i n).clear

/-- Local lower bound on the number of relative Gδ factors.
The answer regions only have to be disjoint in carrier from Z. -/
theorem many_factors (basis : Certification.HasBasis X)
    (size : GDeltaIndex μ Z ι) (le : Z ≤ C D) (live : Z ≠ ⊥)
    (P : ℕ → Order.Ideal H) (row : ∀ n, D ∈ saturate J (P n))
    (off : ∀ E ≤ D, (∀ k, E ∈ P k) → E ∈ avoids J Z) : DominatingIndex ι := by
  by_contra small
  obtain ⟨E, sub, good, hit⟩ := meets_good_piece basis small size le live P row
  exact hit (Disjoint.eq_bot (off E sub good))

theorem deadline_factors (basis : Certification.HasBasis X)
    {A : ℕ → ℕ → X} (task : ∀ D, D ∈ P ↔ On A J D)
    (anti : ∀ k, Antitone (A k)) (rows : ∀ k, Deadlines SigmaFrameHom.id (A k))
    (sub : Z ≤ O) (nz : Z ≠ ⊥) (size : GDeltaIndex μ Z ι) : DominatingIndex ι := by
  have p := (task ⊥).mpr fun _ => ⟨0, inf_bot_eq _⟩
  refine many_factors basis size (sub.trans (obstruction_le_carrier p)) nz
    (fun k => deadlineIdeal J (anti k)) ?_ fun E _ good => ?_
  · intro k
    obtain ⟨W, cov, ok⟩ := rows k
    refine ⟨W, by rw [cov, (J).map_top], fun i => ?_⟩
    obtain ⟨n, off⟩ := ok i
    change A k n ⊓ W i = ⊥ at off
    exact ⟨n, by rw [inf_top_eq, ← (J).map_inf, off, (J).map_bot]⟩
  exact (deadline_closed task).forced.mpr (inf_le_left.trans sub) ((task E).mpr good)

/-- Every nonempty piece cut out by relatively few Gδ requirements
has the same intersection complexity as the whole obstruction. -/
theorem deadline_meet_size [Nonempty ι] (basis : Certification.HasBasis X)
    {A : ℕ → ℕ → X} (task : ∀ D, D ∈ P ↔ On A J D)
    (anti : ∀ k, Antitone (A k)) (rows : ∀ k, Deadlines SigmaFrameHom.id (A k))
    (g : IsGDelta Z) (nz : O ⊓ Z ≠ ⊥) :
    GDeltaIndex μ (O ⊓ Z) ι ↔ DominatingIndex ι := by
  refine ⟨deadline_factors basis task anti rows inf_le_left nz, fun dom => ?_⟩
  obtain ⟨G, y, eq⟩ := (deadline_size basis task anti rows
    (fun e => nz (by rw [e, bot_inf_eq]))).mpr dom
  refine ⟨fun i => G i ⊓ Z, fun i => (y i).inf g, ?_⟩
  rw [← eq]
  exact le_antisymm
    (le_inf (le_inf (inf_le_left.trans (iInf_mono fun _ => inf_le_left)) inf_le_right)
      (inf_le_left.trans ((iInf_le _ (Classical.arbitrary ι)).trans inf_le_right)))
    (le_inf (le_iInf fun i => le_inf
      (inf_le_left.trans (inf_le_left.trans (iInf_le G i))) inf_le_right)
        (inf_le_left.trans inf_le_right))

theorem deadline_no_gdelta (basis : Certification.HasBasis X)
    {A : ℕ → ℕ → X} (task : ∀ D, D ∈ P ↔ On A J D)
    (anti : ∀ k, Antitone (A k)) (rows : ∀ k, Deadlines SigmaFrameHom.id (A k))
    (g : IsGDelta Z) (sub : Z ⊓ R ≤ O) : Z ⊓ R = ⊥ := by
  by_contra nz
  exact not_countable_index (deadline_factors basis task anti rows sub nz
    ⟨fun _ => Z, fun _ => g, by rw [iInf_const]⟩)

end
end LocaleLean.Integration.EventTask
