/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PiecewiseContinuity
import LocaleLean.Integration.RandomTicket

/-! # Refining a countable closed cover into a closed partition

Each difference from the previous finite union is relatively open
in one closed region. Separate its clopen certificates, obtaining
disjoint closed pieces and preserving coverage on every restriction.
-/

open LocaleLean.Integration Order SigmaValuation SigmaCompleteLattice
noncomputable section
namespace SigmaSublocale
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
local notation "L" => SigmaSublocale X
local notation "B" => Clopen (SigmaSublocale X)
variable {μ : SigmaValuation X} [IsFiniteValuation μ]
  {F : SigmaSublocale Y → SigmaSublocale X} {A D : SigmaSublocale X}

structure ClosedPartition (u : ℕ → X) : Prop where
  disjoint : Pairwise (fun i j => Disjoint (closedSub (u i)) (closedSub (u j)))
  cover : (⨅ n, openSub (u n)) = ⊥

theorem ClosedPartition.join {u : ℕ → X} (s : ClosedPartition u) (Z : L) :
    Z = ⨆ n, Z ⊓ closedSub (u n) :=
  (inf_top_eq Z).symm.trans (local_join_of_complements isCompl_top_bot
    (fun n => closedSub_isCompl_openSub (u n)) s.cover.symm Z)

namespace ClosedPartition

variable (u : ℕ → X)

def prior : ℕ → X := Nat.rec ⊤ fun n x => x ⊓ u n

theorem prior_le {i j : ℕ} (l : i < j) : prior u j ≤ u i := by
  have a : Antitone (prior u) := antitone_nat_of_succ_le (fun _ => inf_le_left)
  exact (a (show i+1 ≤ j from l)).trans (inf_le_right (a := prior u i))

theorem pieces (g : ClopenGenerated X) :
    ∃ v : ℕ → ℕ → X,
      (∀ i, Pairwise (fun j k => Disjoint (closedSub (v i j)) (closedSub (v i k)))) ∧
      (∀ i j, closedSub (v i j) ≤ openSub (prior u i) ⊓ closedSub (u i)) ∧
      ∀ i (D : L), (∀ j, D ≤ openSub (v i j)) → D ≤ openSub (prior u i) →
        D ≤ openSub (u i) := by
  choose a e using (fun i => g (prior u i))
  choose b r d using (fun i => CantorSpace.disjoint_certificates (a i))
  have q (i) := (r i).trans (e i)
  let v := fun i j => (b i j).compl ⊔ u i
  have t (i j) : closedSub (v i j) = openSub (b i j).elt ⊓ closedSub (u i) := by
    rw [show v i j = _ ⊔ u i from rfl,closedSub_sup,openSub_eq_closedSub (b i j).isCompl']
  refine ⟨v,fun i j k h => ?_,fun i j => ?_,fun i Z m l => ?_⟩
  · change Disjoint (closedSub (v i j)) (closedSub (v i k))
    rw [t,t]
    apply Disjoint.mono inf_le_left inf_le_left
    rw [disjoint_iff,← openSub_inf,(d i h).eq_bot,openSub_bot]
  · rw [t]
    exact inf_le_inf_right _ (openSub_mono ((le_σSup _ j).trans_eq (q i)))
  apply (openSub_isCompl_closedSub _).le_left_iff.mpr
  rw [disjoint_iff,← inf_eq_left.mpr l,inf_right_comm,← q i,inf_openSub_σSup]
  refine bot_unique (SigmaSublocale.iSup_le _ _ fun j => ?_)
  rw [inf_assoc,inf_comm (closedSub _),← t]
  exact ((openSub_isCompl_closedSub _).disjoint.mono_left (m j)).le_bot

theorem refine (g : ClopenGenerated X) (c : (⨅ n, openSub (u n)) = ⊥) :
    ∃ w : ℕ → X, ClosedPartition w ∧ ∀ i, ∃ j, closedSub (w i) ≤ closedSub (u j) := by
  obtain ⟨v,d,k,m⟩ := pieces u g
  let w := fun n : ℕ => v n.unpair.1 n.unpair.2
  have l {i j} (e : i < j) (x y : ℕ) : Disjoint (closedSub (v i x)) (closedSub (v j y)) :=
    (closedSub_isCompl_openSub (u i)).disjoint.mono ((k i x).trans inf_le_right)
      (((k j y).trans inf_le_left).trans (openSub_mono (prior_le u e)))
  refine ⟨w,⟨fun i j n => ?_,?_⟩,fun i => ⟨_,(k _ _).trans inf_le_right⟩⟩
  · change Disjoint (closedSub (w i)) (closedSub (w j))
    rcases lt_trichotomy i.unpair.1 j.unpair.1 with a|a|a
    · exact l a _ _
    · have b : i.unpair.2 ≠ j.unpair.2 := by
        intro h
        apply n
        calc
          i = Nat.pair i.unpair.1 i.unpair.2 := (Nat.pair_unpair _).symm
          _ = Nat.pair j.unpair.1 j.unpair.2 := by rw [a,h]
          _ = j := Nat.pair_unpair _
      unfold w
      rw [a]
      exact d _ b
    exact (l a _ _).symm
  let Z := ⨅ n, openSub (w n)
  have r (i j) : Z ≤ openSub (v i j) := by
    simpa only [w,Nat.unpair_pair] using
      (_root_.iInf_le (fun n => openSub (w n)) (Nat.pair i j))
  have e (i) : Z ≤ openSub (prior u i) := by
    induction i with
    | zero => rw [show prior u 0 = ⊤ from rfl,openSub_top]; exact le_top
    | succ i ih =>
      rw [show prior u (i+1) = prior u i ⊓ u i from rfl,openSub_inf]
      exact le_inf ih (m i Z (r i) ih)
  exact bot_unique (show Z ≤ ⊥ by rw [← c]; exact _root_.le_iInf fun i => m i Z (r i) (e i))

end ClosedPartition

theorem continuous_partition [IsRegularσFrame X] [IsRegularσFrame Y]
    (fit : IsFitted X) (faith : Random.IsFaithful μ)
    (basis : SigmaFrame.HasCountableBasis X) (h : IsCoframeMap F) :
    ∃ w : ℕ → X, ClosedPartition w ∧ ∀ i, VisibleOn F (closedSub (w i)) := by
  obtain ⟨u,m,e,-⟩ := closed_cover fit faith basis h
  obtain ⟨w,d,r⟩ := ClosedPartition.refine u faith.clopen_generated e
  exact ⟨w,d,fun i => (m _).down (r i).choose_spec⟩

end SigmaSublocale
end
