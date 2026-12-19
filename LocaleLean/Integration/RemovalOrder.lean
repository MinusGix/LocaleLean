/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.RemovalTask
import LocaleLean.Integration.CertificateCost
import LocaleLean.Integration.ExactRemoval

/-! # No minimal observer removing a nonempty null sublocale

Keep the new reports only inside a suitably chosen old neighbourhood
of the prescribed sublocale. This preserves removal and can omit any
one chosen extra observation. Exact removal is preserved too.
-/

namespace LocaleLean.Integration.EventTask
open SigmaCompleteLattice SigmaValuation Conditioning TailLaw
open SigmaSublocale (IsFitted openSub)
noncomputable section
universe u
variable {X : Type u} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]
  {fit : IsFitted X} {Z Y : SigmaSublocale X}
local notation "H" => Hull μ fit
local notation "J" => embed μ fit

/-- Even if the label alone has to specify a neighbourhood that
has been ruled out, the infimum of the expected integer is zero. -/
theorem removal_cost (null : μ.outerSub Z = 0) :
    bestMean (mass μ fit) (refute J Z) = 0 :=
  cheap_of_union (faithful μ fit) (hull_boolean fit) (fun _ a _ d => refute_join d a)
    (refute_feasible.mpr null)

variable {S : Set (Hull μ fit)} {F : Hull μ fit}

theorem Removes.restrict (s : ReportFamily J S) (h : Removes J Z S)
    {U : X} (cover : Z ≤ openSub U) :
    Removes J Z (RestrictTrace μ fit S (J U)) := by
  intro E ne
  by_cases zero : J U ⊓ E = ⊥
  · refine ⟨J ⊤, ⟨s.old ⊤, ⊤, rfl⟩, ?_⟩
    rw [(J).map_top, top_inf_eq]
    exact ⟨ne, U, cover, (disjoint_iff.mpr zero).symm⟩
  obtain ⟨A, a, hit, ok⟩ := h _ zero
  refine ⟨A ⊓ J U, ⟨s.inf a (s.old _), ⊥, ?_⟩, by rw [inf_assoc]; exact ⟨hit, ok⟩⟩
  rw [sup_eq_right.mpr inf_le_right, (J).map_bot, bot_sup_eq]

/-- Shrink a neighbourhood U while retaining a list of comparisons.
The ith comparison concerns only points outside the first i+1
members of an exhaustion of U. -/
private theorem reserve_neighbourhood {U : X} (cover : Z ≤ openSub U)
    (null : μ.outerSub Z = 0) {W R : ℕ → X} (eq : U = σSup W)
    (off : ∀ i k, k ≤ i → R i ⊓ W k = ⊥) (F : H) :
    ∃ E, Z ≤ openSub E ∧ E ≤ U ∧ ∀ i, J (R i) ≤ F ⊔ J E → J (R i) ≤ F := by
  have reserve (i) : ∃ T, Z ≤ openSub T ∧ (J (R i) ≤ F ⊔ J T → J (R i) ≤ F) := by
    by_cases h : J (R i) ≤ F
    · exact ⟨U, cover, fun _ => h⟩
    obtain ⟨T, ok, ne⟩ := TailLaw.escape fit (null_neighborhood null) h
    exact ⟨T, ok, fun e => (ne e).elim⟩
  choose T near keep using reserve
  let L (k : ℕ) := (Finset.range k).inf T
  let V (k) := W k ⊓ L k
  have all (k) : Z ≤ openSub (L k) := by
    unfold L
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.range_add_one, Finset.inf_insert, SigmaSublocale.openSub_inf]
      exact le_inf (near k) ih
  have full : Z ≤ openSub (σSup V) := by
    rw [← inf_eq_left.mpr cover, eq, SigmaSublocale.inf_openSub_σSup]
    apply SigmaSublocale.iSup_le
    intro k
    refine (le_inf (inf_le_right (b := openSub (W k))) (inf_le_left.trans (all k))).trans ?_
    rw [← SigmaSublocale.openSub_inf]
    exact SigmaSublocale.openSub_mono (le_σSup V k)
  have safe (i) : R i ⊓ σSup V ≤ T i := by
    rw [SigmaFrame.inf_σSup_eq]
    apply σSup_le
    intro k
    rcases lt_or_ge i k with lt | ge
    · exact inf_le_right.trans (inf_le_right.trans (Finset.inf_le (Finset.mem_range.mpr lt)))
    exact (inf_le_inf_left _ inf_le_left).trans ((off i k ge).le.trans bot_le)
  refine ⟨_, full, (σSup_le_σSup (g := W) (f := V) (fun _ => inf_le_left)).trans eq.ge,
    fun i le => keep i ?_⟩
  rw [← inf_eq_left.mpr le, inf_sup_left]
  exact sup_le_sup inf_le_right (by rw [← map_inf]; exact (J).monotone (safe i))

/-- A non-old test fails to have an old trace on some old closed
region missing Z. No countable presentation of Z is assumed. -/
theorem trace_away [IsRegularσFrame X] (basis : Certification.HasBasis X)
    (null : μ.outerSub Z = 0) (fresh : F ∉ Set.range J) :
    ∃ E, Z ≤ openSub E ∧ ∀ V, F ⊔ J E ≠ J V ⊔ J E := by
  classical
  obtain ⟨I, sub, max⟩ : ∃ I, J I ≤ F ∧ ∀ V, J V ≤ F → J V ≤ J I := by
    obtain ⟨I, e⟩ := old_report F
    exact ⟨I, e.le.trans ((oldInterior μ fit).le _),
      fun V le => (old_le (Set.mem_range_self V) le).trans e.ge⟩
  have bad : ¬ F ≤ J I := fun le => fresh ⟨I, le_antisymm sub le⟩
  obtain ⟨U, cover, gap⟩ := TailLaw.escape fit (null_neighborhood null) bad
  obtain ⟨W, rb, eq⟩ := IsRegularσFrame.exists_rather_below U
  unfold RatherBelow at rb
  choose G off top using rb
  obtain ⟨B, detect⟩ := basis
  let L (i : ℕ) := (Finset.range (i+1)).inf G
  have covers (i) : L i ⊔ U = ⊤ := by
    unfold L
    rw [Finset.inf_sup_distrib_right]
    exact top_unique (Finset.le_inf fun k _ => (top k).ge.trans (sup_comm _ _).le)
  let R (i) := B i ⊓ L i
  have safe (i k) (le : k ≤ i) : R i ⊓ W k = ⊥ := by
    rw [inf_comm]
    exact bot_unique ((inf_le_inf_left _ (inf_le_right.trans (Finset.inf_le
      (Finset.mem_range.mpr (Nat.lt_succ_of_le le))))).trans (off k).le)
  obtain ⟨E, good, le, keep⟩ := reserve_neighbourhood cover null eq safe F
  refine ⟨E, good, fun V e => ?_⟩
  have bound (i : ℕ) (hv : B i ≤ V) : J (B i) ≤ J I ⊔ J U := by
    have r : J (R i) ≤ F ⊔ J E :=
      ((J).monotone (inf_le_left.trans hv)).trans (le_sup_left.trans e.ge)
    have ok := max _ (keep i r)
    rw [← inf_top_eq (B i), ← covers i, inf_sup_left, (J).map_sup]
    exact sup_le_sup ok ((J).monotone inf_le_right)
  let f (i : ℕ) := if B i ≤ V then B i else ⊥
  have g : V ≤ σSup f := by
    by_contra h
    obtain ⟨i, inside, out⟩ := detect _ _ h
    exact out ((show B i = f i from (ite_eq_left inside).symm).le.trans (le_σSup _ i))
  apply gap
  refine (le_sup_left.trans e.le).trans (sup_le (((J).monotone g).trans ?_)
    (((J).monotone le).trans le_sup_right))
  rw [(J).map_σSup]
  apply σSup_le
  intro i
  unfold f
  split
  next h => exact bound i h
  rw [(J).map_bot]
  exact bot_le

/-- One may omit a specified new test, preserve removal of each
part of Z that was removed before, and introduce no new removals. -/
theorem omit_preserving_removals [IsRegularσFrame X] (basis : Certification.HasBasis X)
    (null : μ.outerSub Z = 0) (ref : Refinement μ fit S) (fresh : F ∉ Set.range J) :
    ∃ T, Refinement μ fit T ∧ T ⊆ S ∧ F ∉ T ∧
      ∀ Y ≤ Z, Removes J Y T ↔ Removes J Y S := by
  obtain ⟨U, cov, out⟩ := trace_away basis null fresh
  have s := ref.family fit
  refine ⟨_, ref.restrictTrace fit (s.old U), fun _ h => h.1, ?_, fun Y le =>
    ⟨fun h => h.mono (fun _ m => m.1), fun h => h.restrict s (le.trans cov)⟩⟩
  rintro ⟨_, V, eq⟩
  exact out V eq

theorem weaken_removal [IsRegularσFrame X] (basis : Certification.HasBasis X)
    (null : μ.outerSub Z = 0) (live : ¬ Disjoint (Random.ran μ) Z)
    (ref : Refinement μ fit S) (h : Removes J Z S) :
    ∃ T, Refinement μ fit T ∧ Removes J Z T ∧ T ⊂ S := by
  obtain ⟨F, f, fresh⟩ := Set.not_subset.mp (show ¬ S ⊆ Set.range J from
    fun le => live (original_removes.mp (h.mono le)))
  obtain ⟨T, r, sub, out, keep⟩ := omit_preserving_removals basis null ref fresh
  exact ⟨_, r, (keep _ le_rfl).mpr h, (Set.ssubset_iff_of_subset sub).mpr ⟨_, f, out⟩⟩

def RemovesExactly {B : Type u} [SigmaFrame B] (j : X →σ B) (Z : SigmaSublocale X)
    (S : Set B) : Prop :=
  ∀ Y, Removes j Y S ↔ Y ≤ Z

theorem placement_exact {A : Type u} [SigmaFrame A] {α : SigmaValuation A}
    {a : X →σ A} (R : HullPlacement μ fit α a) (faith : Random.IsFaithful α) :
    RemovesExactly J Z R.reports ↔ SigmaSublocale.RemovesExactly a Z :=
  forall_congr' fun _ => iff_congr (placement_removes R faith) Iff.rfl

theorem weaken_exact [IsRegularσFrame X] (basis : Certification.HasBasis X)
    (null : μ.outerSub Z = 0) (live : ¬ Disjoint (Random.ran μ) Z)
    (ref : Refinement μ fit S) (h : RemovesExactly J Z S) :
    ∃ T, Refinement μ fit T ∧ RemovesExactly J Z T ∧ T ⊂ S := by
  obtain ⟨T, r, ok, sub⟩ := weaken_removal basis null live ref ((h _).mpr le_rfl)
  refine ⟨_, r, fun Y => ⟨fun rem => (h Y).mp (rem.mono sub.1), fun y => ?_⟩, sub⟩
  intro E ne
  obtain ⟨F, f, hit, U, z, d⟩ := ok E ne
  exact ⟨F, f, hit, U, y.trans z, d⟩

end
end LocaleLean.Integration.EventTask
