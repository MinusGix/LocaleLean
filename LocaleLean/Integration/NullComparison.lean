/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.Supports

/-! # The directed orders of classical and pointfree nulls

A monotone cofinal map from ordinary null sets takes every unbounded
family to a cover of the random locale. An unbounded family in the
pointfree order need not itself cover. We also give Tukey connections
in both directions, with no choice of bases for the directed orders.
-/

namespace Order
variable {A B : Type*} [Preorder A] [Preorder B]

/-- A pair witnessing Tukey reducibility of A to B. -/
structure TukeyPair (A B : Type*) [Preorder A] [Preorder B] where
  forward : A → B
  backward : B → A
  bounds : ∀ a b, forward a ≤ b → a ≤ backward b

namespace TukeyPair
variable (e : TukeyPair A B)

theorem unbounded {S : Set A} (h : ¬ BddAbove S) : ¬ BddAbove (e.forward '' S) := by
  rintro ⟨b,hb⟩
  exact h ⟨e.backward b, fun a ha => e.bounds _ _ (hb (Set.mem_image_of_mem _ ha))⟩

theorem cofinal {S : Set B} (h : IsCofinal S) : IsCofinal (e.backward '' S) := by
  intro a
  obtain ⟨b,hb,le⟩ := h (e.forward a)
  exact ⟨_, Set.mem_image_of_mem _ hb, e.bounds _ _ le⟩

end TukeyPair
end Order

namespace CantorSpace.NullPieces
open Filter MeasureTheory TopologicalSpace FiniteChanges Order NoAlarm
open SigmaSublocale
noncomputable section
local notation "Ω" => ℕ → Bool
local notation "V" => Opens Ω
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale X
local notation "m" => cantorMeasure
local notation "μ" => randomValuation

private def hull (A : Set Ω) : L :=
  ⨅ v : {v : V // A ⊆ v}, openSub (randomMap v.val)

private theorem hull_le {A : Set Ω} (v : V) (le : A ⊆ v) :
    hull A ≤ openSub (randomMap v) :=
  _root_.iInf_le (fun w : {w : V // A ⊆ w} => openSub (randomMap w.val)) ⟨v,le⟩

private theorem hull_null (A : StreamNull) : (μ).outerSub (hull A.val) = 0 := by
  obtain ⟨q,_,U,sub,eq⟩ := envelope A
  have le : hull A.val ≤ q.val := eq.ge.trans' (SigmaSublocale.le_iInf _ _ fun i =>
    hull_le _ (sub i))
  exact (μ).nullPieces_lower le q.property

/-- Meet all random opens whose ordinary representatives cover all
finite modifications of A. -/
def orbitHull : StreamNull →o Piece where
  toFun A := ⟨hull (saturate A.val), hull_null ⟨_, saturate_null A.property⟩⟩
  monotone' := by
    intro A B h
    change hull (saturate A.val) ≤ hull (saturate B.val)
    apply _root_.le_iInf
    intro v
    apply hull_le
    rintro x ⟨y,hy,e⟩
    exact v.property ⟨y,h hy,e⟩

theorem le_orbitHull (p : Piece) (A : StreamNull) (h : Describes p A) :
    p ≤ orbitHull A := by
  change p.val ≤ hull (saturate A.val)
  apply _root_.le_iInf
  intro v
  exact h _ ((subset_saturate _).trans v.property)

theorem orbitHull_cofinal : IsCofinal (Set.range orbitHull) := by
  intro p
  obtain ⟨A,h⟩ := describe p
  exact ⟨_, Set.mem_range_self A, le_orbitHull p A h⟩

/-- Even a proper bound in the full sublocale lattice forces a common
ordinary null upper bound on the inputs. -/
theorem orbitHull_bounded {Z : L} (h : Z ≠ ⊤) :
    ∃ E : StreamNull, ∀ A, (orbitHull A).val ≤ Z → A ≤ E := by
  classical
  have ex : ∃ u, Z ≤ openSub u ∧ u ≠ ⊤ := by
    by_contra! bad
    exact h (top_unique (random_fitted _ _ fun u le => by rw [bad _ le, openSub_top]))
  obtain ⟨u,sub,proper⟩ := ex
  obtain ⟨E,good⟩ := support_hit u
  refine ⟨E, fun A le x hx => ?_⟩
  by_contra outside
  let K := clearCongr (SigmaIdeal.principal u)
  have inside : K ≤ (orbitHull A).val := by
    apply _root_.le_iInf
    intro v
    apply good x outside v.val
    rintro y ⟨z, hz, eq⟩
    obtain rfl : z = x := hz
    exact v.property ⟨z,hx,eq⟩
  have killed := (le_open_iff_top_rel K _).mp (inside.trans (le.trans sub))
  have zero : K.rel ⊥ u := (clearCongr_rel_bot _ _).mpr (le_refl u)
  exact proper (top_unique ((clearCongr_rel_bot _ _).mp (K.trans zero (K.symm killed))))

theorem piece_proper (p : Piece) : p.val ≠ ⊤ := by
  intro eq
  have z := p.property
  change (μ).outerSub p.val = 0 at z
  rw [eq, (μ).outerSub_top, SigmaValuation.IsProbabilityValuation.measure_top] at z
  exact one_ne_zero z

/-- Send each ordinary null to its orbit hull. -/
def toPieces : TukeyPair StreamNull Piece where
  forward := orbitHull
  backward p := (orbitHull_bounded (piece_proper p)).choose
  bounds A p le := (orbitHull_bounded (piece_proper p)).choose_spec A le

/-- In the other direction choose one countable open description. -/
def toStreams : TukeyPair Piece StreamNull where
  forward p := (describe p).choose
  backward := orbitHull
  bounds p _ le := (le_orbitHull p _ (describe p).choose_spec).trans (orbitHull.monotone le)

/-- The hull images of a classical family either have a common null
bound or cover the entire random locale. -/
theorem orbitHull_covers_iff (S : Set StreamNull) :
    Covers (orbitHull '' S) ↔ ¬ BddAbove S := by
  constructor
  · rintro cover ⟨A,hA⟩
    have le : SupSet.sSup (Subtype.val '' (orbitHull '' S)) ≤ (orbitHull A).val := by
      apply _root_.sSup_le
      rintro _ ⟨_,⟨B,hB,rfl⟩,rfl⟩
      exact orbitHull.monotone (hA hB)
    exact piece_proper _ (top_unique (((covers_iff _).mp cover).ge.trans le))
  intro unbounded
  rw [covers_iff]
  by_contra bad
  obtain ⟨E,h⟩ := orbitHull_bounded bad
  exact unbounded ⟨E, fun A ha => h _ (_root_.le_sSup
    (Set.mem_image_of_mem _ (Set.mem_image_of_mem _ ha)))⟩

end
end CantorSpace.NullPieces
