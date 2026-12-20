/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.UltrafilterData
import Mathlib.Order.Filter.Ultrafilter.Cardinality

/-! # Maximal diversity with fixed ordinary price data

There are two-to-the-continuum many pairwise nonisomorphic region
lattices already among the free ultrafilter examples. They have the
same complemented order and the same ordinary outer prices there.
-/

open TopologicalSpace SigmaValuation SigmaValuation.FiniteLaw SigmaCompleteLattice
open LocaleLean.Integration Order SpatialRegions SpatialRegions.FilterOpens
open scoped ENNReal
noncomputable section
namespace FreeUltrafilterLogic
open Cardinal
local notation "Codes" => Set (Set ℕ)

theorem many_free : #Codes ≤ #Free := by
  let π : ℕ ⊕ Free → Ultrafilter ℕ := Sum.elim pure Subtype.val
  have r : Function.Surjective π := by
    intro f
    rcases f.le_cofinite_or_eq_pure with t|⟨x,rfl⟩
    · exact ⟨Sum.inr ⟨_,t⟩,rfl⟩
    exact ⟨Sum.inl x,rfl⟩
  have b := Cardinal.mk_le_of_surjective r
  rw [Cardinal.mk_ultrafilter_of_infinite,← Cardinal.mk_set,← Cardinal.mk_set,
    Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_nat,
    Cardinal.add_eq_max le_rfl] at b
  have t : ℵ₀ < #Codes := by
    rw [Cardinal.mk_set (α := Set ℕ)]
    exact lt_of_le_of_lt (Cardinal.mk_set_nat.symm ▸ Cardinal.aleph0_le_continuum)
      (Cardinal.cantor _)
  exact (le_max_iff.mp b).resolve_left t.not_ge

def same : Setoid Free where
  r u v := Nonempty (Region u ≃o Region v)
  iseqv := ⟨fun _ => ⟨OrderIso.refl _⟩,fun ⟨e⟩ => ⟨e.symm⟩,fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

theorem many_types : #Codes ≤ #(Quotient same) := by
  classical
  let q := @Quotient.mk _ same
  have t (u : Free) : Nonempty (Region u ≃o Region (q u).out) :=
    @Quotient.exact _ same _ _ (q u).out_eq.symm
  let e u := Classical.choice (t u)
  let g (u : Free) := (q u,(rename (e u) : ℕ → ℕ))
  have k : Function.Injective g := by
    intro u v a
    obtain ⟨l,r⟩ := Prod.mk.inj a
    apply Subtype.ext
    apply Ultrafilter.ext
    intro S
    rw [rename_sets (e u),rename_sets (e v)]
    rw [r]
    exact Iff.of_eq (congrArg (fun z : Quotient same => rename (e v) '' S ∈ z.out.val) l)
  have b := many_free.trans (Cardinal.mk_le_of_injective k)
  simp only [Cardinal.mk_prod,Cardinal.mk_arrow,Cardinal.lift_id,Cardinal.mk_nat,
    Cardinal.aleph0_power_aleph0] at b
  have t : 𝔠 < #Codes := by
    rw [Cardinal.mk_set (α := Set ℕ),Cardinal.mk_set_nat]
    exact Cardinal.cantor _
  exact (le_max_iff.mp
    (b.trans (Cardinal.mul_le_max_of_aleph0_le_right Cardinal.aleph0_le_continuum))).resolve_right
      t.not_ge

theorem distinct :
    ∃ f : Codes → Free, ∀ i j, i ≠ j → ¬ Nonempty (Region (f i) ≃o Region (f j)) := by
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp many_types
  refine ⟨fun i => (e i).out,fun i j n t => n (e.injective ?_)⟩
  exact (e i).out_eq.symm.trans ((Quotient.sound (s := same) t).trans (e j).out_eq)

open ProbabilityLaw

/-- The verified data retained across all examples. -/
structure SameOuterData (u v : Free) : Prop where
  mix_eq : ∀ p q, laws u v (mix p q) = mix (laws u v p) (laws u v q)
  prices : ∀ p c, (laws u v p).val.outerSub c.elt = p.val.outerSub (tests u v c).elt
  faithful : ∀ p, Random.IsFaithful (laws u v p).val ↔ Random.IsFaithful p.val
  extension : ∀ p, (∃ ρ : SigmaValuation (Region v), ρ.onOpens = (laws u v p).val) ↔
    ∃ ρ : SigmaValuation (Region u), ρ.onOpens = p.val
  boolean : ∀ p, (∃ ρ : SigmaValuation (Region u), ρ.onOpens = p.val) → ∀ c,
    (laws u v p).finite.price c.elt = p.finite.price (tests u v c).elt

theorem diversity :
    ∃ f : Codes → Free, (∀ i j, SameOuterData (f i) (f j)) ∧
      ∀ i j, i ≠ j → ¬ Nonempty (Region (f i) ≃o Region (f j)) := by
  obtain ⟨f,l⟩ := distinct
  exact ⟨f,fun _ _ => ⟨mixes _ _,outer_prices _ _,strict_laws _ _,
    extendible_laws _ _,boolean_prices _ _⟩,l⟩

end FreeUltrafilterLogic
end
