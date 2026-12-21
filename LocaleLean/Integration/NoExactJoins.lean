/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.NoExactPart
import LocaleLean.Integration.NullBoolean

/-! # Countable joins cannot create a first nonempty exact part -/

open scoped ENNReal
open SigmaCompleteLattice LocaleLean.Integration
namespace SigmaSublocale
variable {X : Type*} [SigmaFrame X] {T Y Z : SigmaSublocale X}
open SigmaValuation

/-- The regions whose only Gδ subregion is empty. -/
def withoutExact (X : Type*) [SigmaFrame X] : Set (SigmaSublocale X) := {T | NoGDeltaPart T}

theorem withoutExact_lower (X : Type*) [SigmaFrame X] : IsLowerSet (withoutExact X) :=
  fun _ _ l h => NoGDeltaPart.mono h l

theorem withoutExact_bot (X : Type*) [SigmaFrame X] : ⊥ ∈ withoutExact X :=
  fun _ l _ => bot_unique l

variable {μ : SigmaValuation X} [μ.IsFiniteValuation]
  (base : ClopenGenerated X) (basis : SigmaFrame.HasCountableBasis X)
  (f : Random.IsFaithful μ)
include f

theorem NoGDeltaPart.null (fit : IsFitted X) (h : T.NoGDeltaPart) : μ.outerSub T = 0 :=
  (Random.null_iff_no_complemented μ fit f T).mpr fun B l c =>
    h B l (gdelta_of_complemented fit c)

include base basis

/-- Uniform avoidance by one open. In particular no nonempty Gδ can
be covered by countably many regions without a nonempty Gδ part. -/
theorem NoGDeltaPart.avoid (R : ℕ → SigmaSublocale X) (h : ∀ i, (R i).NoGDeltaPart)
    (n : Y ≠ ⊥) (g : IsGDelta Y) :
    ∃ w, (∀ i, R i ≤ openSub w) ∧ ¬ Y ≤ openSub w := by
  obtain ⟨U,e⟩ := g
  apply Thinning.meet_demands μ f U (fun i v => R i ≤ openSub v) _ _ basis n e
  · intro i v good r room
    have l : μ.outerSub (R i) < ENNReal.ofReal (r - (μ v).toReal) := by
      rw [(h i).null f (Conditioning.fitted_of_clopens base)]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr room)
    obtain ⟨u,k⟩ := iInf_lt_iff.mp l
    obtain ⟨a,p⟩ := iInf_lt_iff.mp k
    obtain ⟨w,b,c,d,t⟩ := (h i).shrink base basis good (show v ≤ v ⊔ u from le_sup_left)
      (a.trans (openSub_mono le_sup_right))
    refine ⟨w,b,d,?_,t⟩
    have z := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨μ.measure_ne_top _,μ.measure_ne_top _⟩) ((μ.mono c).trans (μ.map_sup v u))
    rw [ENNReal.toReal_add (μ.measure_ne_top _) (μ.measure_ne_top _)] at z
    exact z.trans_lt (lt_sub_iff_add_lt'.mp (ENNReal.toReal_lt_of_lt_ofReal p))
  exact fun _ _ _ l k => le_trans k (openSub_mono l)

theorem withoutExact_closed (S : Set (SigmaSublocale X))
    (h : S ⊆ withoutExact X) (ct : S.Countable) :
    SupSet.sSup S ∈ withoutExact X := by
  intro Y l g
  by_contra n
  obtain ⟨R,e⟩ := (ct.insert ⊥).exists_eq_range (Set.insert_nonempty _ _)
  have a (i) : (R i).NoGDeltaPart :=
    Set.insert_subset (withoutExact_bot X) h (e.symm ▸ Set.mem_range_self i)
  obtain ⟨w,q,t⟩ := NoGDeltaPart.avoid base basis f R a n g
  apply t (l.trans (_root_.sSup_le ?_))
  intro Z m
  obtain ⟨i,rfl⟩ : Z ∈ Set.range R := e ▸ Set.mem_insert_of_mem _ m
  exact q i

theorem noGDeltaPart_of_countable_cover (A : SigmaSublocale X) :
    (∀ R : ℕ → SigmaSublocale X, (∀ i, (R i).NoGDeltaPart) → A ≤ ⨆ i, R i →
      A.NoGDeltaPart) := by
  intro R k l
  exact withoutExact_lower X l (withoutExact_closed base basis f _
    (Set.range_subset_iff.mpr k) (Set.countable_range R))

end SigmaSublocale
