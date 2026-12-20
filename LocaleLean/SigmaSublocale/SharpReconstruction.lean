/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Congruence.Selection

/-! # Sharpness of the reconstruction hypothesis

Two different universal statements about lower families closed under
countable joins force the selection hypothesis. Even surjectivity alone
suffices. Necessity is for the uniform theorem over all such families.
-/

namespace Order
variable {L : Type*} [CompleteLattice L]

/-- Closure under all countable joins, including the empty join. -/
def CountablyClosed (P : Set L) : Prop := ∀ S ⊆ P, S.Countable → sSup S ∈ P

/-- Internal countable selection on k. No assertion about external covers. -/
def InternalSelection (k : L) : Prop :=
  ∀ S : Set L, (∀ x ∈ S, x ≤ k) → ∃ R ⊆ S, R.Countable ∧ sSup S ≤ sSup R

theorem InternalSelection.mem {k : L} (sel : InternalSelection k) {P : Set L}
    (lower : IsLowerSet P) (closed : CountablyClosed P)
    (h : ∀ b, (∀ x ∈ P, x ≤ k → x ≤ b) → k ≤ b) : k ∈ P := by
  let S := {x | x ∈ P ∧ x ≤ k}
  obtain ⟨R, sub, ct, cov⟩ := sel S fun _ hx => hx.2
  exact lower ((h _ fun x hx le => le_sSup (show x ∈ S from ⟨hx, le⟩)).trans cov)
    (closed R (fun _ hx => (sub hx).1) ct)

/-- Lower closure under countable joins of a given family of pieces. -/
def countableHull (S : Set L) := {x | ∃ T ⊆ S, T.Countable ∧ x ≤ sSup T}

theorem subset_countableHull (S : Set L) : S ⊆ countableHull S :=
  fun x h => ⟨{x}, Set.singleton_subset_iff.mpr h, Set.countable_singleton _,
    le_sSup (Set.mem_singleton _)⟩

theorem countableHull_lower (S : Set L) : IsLowerSet (countableHull S) := by
  rintro _ _ le ⟨T, sub, ct, h⟩
  exact ⟨T, sub, ct, le.trans h⟩

theorem countableHull_closed (S : Set L) : CountablyClosed (countableHull S) := by
  intro R sub ct
  have pick (x : R) : ∃ T ⊆ S, T.Countable ∧ x.val ≤ sSup T := sub x.property
  choose T incl count cov using pick
  have : Countable R := ct.to_subtype
  refine ⟨⋃ x, T x, Set.iUnion_subset incl, Set.countable_iUnion count, sSup_le fun x hx => ?_⟩
  exact (cov ⟨x, hx⟩).trans (sSup_le_sSup (Set.subset_iUnion T _))

/-- Adjoin a piece k to a lower family and close under joins with k. -/
private def adjoinPiece (P : Set L) (k : L) := {x | ∃ p ∈ P, x ≤ k ⊔ p}

private theorem adjoin_lower (P : Set L) (k : L) : IsLowerSet (adjoinPiece P k) := by
  rintro _ _ le ⟨p, hp, h⟩
  exact ⟨p, hp, le.trans h⟩

private theorem adjoin_closed {P : Set L} (closed : CountablyClosed P) (k : L) :
    CountablyClosed (adjoinPiece P k) := by
  intro R sub ct
  have pick (x : R) : ∃ p ∈ P, x.val ≤ k ⊔ p := sub x.property
  choose p mem cov using pick
  have : Countable R := ct.to_subtype
  refine ⟨_, closed _ (Set.range_subset_iff.mpr mem) (Set.countable_range _), sSup_le ?_⟩
  exact fun x hx => (cov ⟨x, hx⟩).trans
    (sup_le_sup_left (le_sSup (Set.mem_range_self _)) _)

open BoundedJoinIdeal

/-- The trace embedding on every interval. -/
def TracesSeparate (L : Type*) [CompleteLattice L] : Prop :=
  ∀ P : Set L, ∀ lower : IsLowerSet P, CountablyClosed P →
    Function.Injective (fun a : Set.Iic (sSup P) => trace lower a.val)

/-- Every intrinsic ideal in every such lower family is realizable. -/
def TracesSurject (L : Type*) [CompleteLattice L] : Prop :=
  ∀ P : Set L, ∀ lower : IsLowerSet P, CountablyClosed P → Function.Surjective (trace lower)

theorem GeneratedByCountableSubcovers.separate (gen : GeneratedByCountableSubcovers L) :
    TracesSeparate L := fun _ lower closed => (intervalIso gen lower closed).injective

theorem GeneratedByCountableSubcovers.surject (gen : GeneratedByCountableSubcovers L) :
    TracesSurject L := fun _ lower closed I => ⟨I.realize, trace_realize gen lower closed I⟩

/-- If external selection fails for k, the countable hull of a bad cover
cannot distinguish k from the join of its pieces. -/
theorem InternalSelection.external_of_separate {k : L} (sel : InternalSelection k)
    (sep : TracesSeparate L) : HasCountableSubcover k := by
  intro S h
  let P := countableHull S
  have lower := countableHull_lower S
  have closed := countableHull_closed S
  have le : k ≤ sSup P := h.trans (sSup_le_sSup (subset_countableHull S))
  change k ∈ P
  apply sel.mem lower closed
  intro b hb
  have e : (⟨k, le⟩ : Set.Iic (sSup P)) = ⟨k ⊓ b, inf_le_left.trans le⟩ := by
    apply sep P lower closed
    exact Subtype.ext (Set.ext fun x => ⟨fun hx => le_inf hx (hb x x.property hx),
      fun hx => le_trans hx inf_le_left⟩)
  exact (congrArg Subtype.val e).le.trans inf_le_right

end Order

namespace Order.InternalSelection
variable {L : Type*} [Order.Coframe L] {k : L}

/-- In the enlarged family every join of members of P bounded there
still belongs to P. Only finite distributivity is needed. -/
private theorem join_mem (sel : InternalSelection k) {P : Set L}
    (lower : IsLowerSet P) (closed : CountablyClosed P)
    {S : Set L} (sub : S ⊆ P) (bound : sSup S ∈ adjoinPiece P k) : sSup S ∈ P := by
  obtain ⟨p, hp, le⟩ := bound
  let f (x : L) := x ⊓ k
  obtain ⟨R, incl, ct, cov⟩ := sel (f '' S) (by rintro _ ⟨x, _, rfl⟩; exact inf_le_right)
  have subR : R ⊆ P := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := incl hx
    exact lower inf_le_left (sub hy)
  refine lower (sSup_le fun x hx => ?_)
    (closed _ (Set.insert_subset hp subR) (ct.insert _))
  have e : x = x ⊓ k ⊔ x ⊓ p := by
    rw [← inf_sup_left, inf_eq_left.mpr ((le_sSup hx).trans le)]
  rw [e]
  exact sup_le ((le_sSup (Set.mem_image_of_mem f hx)).trans
    (cov.trans (sSup_le_sSup (Set.subset_insert _ _))))
    (inf_le_right.trans (le_sSup (Set.mem_insert _ _)))

open BoundedJoinIdeal

/-- If external selection fails, adjoin k to the countable hull of a
bad cover. The old hull is now an intrinsic ideal with no realization. -/
theorem external_of_surject (sel : InternalSelection k)
    (surj : TracesSurject L) : HasCountableSubcover k := by
  intro S h
  let P := countableHull S
  let Q := adjoinPiece P k
  have lower := countableHull_lower S
  have closed := countableHull_closed S
  have lowQ := adjoin_lower P k
  let I : BoundedJoinIdeal Q := by
    refine ⟨{x | x.val ∈ P}, fun _ _ le hx => lower le hx, ?_⟩
    intro T sub x hx
    obtain ⟨y, hy, eq⟩ := lub_of_bound lowQ T x.property (fun _ ht => hx.1 ht)
    have mem : sSup (Subtype.val '' T) ∈ Q := eq ▸ y.property
    change x.val ∈ P
    rw [hx.unique hy, eq]
    exact sel.join_mem lower closed (by rintro _ ⟨z, hz, rfl⟩; exact sub hz) mem
  obtain ⟨b, hb⟩ := surj Q lowQ (adjoin_closed closed k) I
  have le : k ≤ b := h.trans (sSup_le fun x hx => by
    have px := subset_countableHull S hx
    let y : Q := ⟨x, x, px, le_sup_right⟩
    exact (show y ∈ (trace lowQ b).val by rw [hb]; exact px))
  have hk : k ∈ Q := ⟨_, closed ∅ (Set.empty_subset _) Set.countable_empty, le_sup_left⟩
  change (⟨k, hk⟩ : Q) ∈ I.val
  rw [← hb]
  exact le

end Order.InternalSelection

namespace SigmaSublocale
open Order
variable {X : Type*} [SigmaFrame X]

/-- Either half of uniform reconstruction forces countable selection. -/
theorem reconstruction_iff_countableMeets (principal : SigmaFrame.HasPrincipalIdeals X) :
    (TracesSeparate (SigmaSublocale X) ∨ TracesSurject (SigmaSublocale X)) ↔
      ∀ u : X, CountableMeetsAt u := by
  constructor
  · intro h u
    have sel : InternalSelection (clearCongr (SigmaIdeal.principal u)) :=
      internal_clear_selection principal
    exact countableMeetsAt_of_clear u (h.elim sel.external_of_separate sel.external_of_surject)
  exact fun h => .inl ((generated_iff_countableMeets principal).mpr h).separate

end SigmaSublocale
