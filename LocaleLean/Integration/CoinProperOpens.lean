/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.NullCardinals
import LocaleLean.Integration.ClosedNullIdeal

/-! # Cofinality of the proper observable opens of random coins

Every null region lies in a proper open. Conversely a single null
region associated to a proper open forces any proper open above it
to dominate a finite bit flip after one basic implication.
-/

open Cardinal Order SigmaSublocale SigmaCompleteLattice
noncomputable section
namespace CantorSpace.NullPieces
open NoAlarm FiniteChanges TopologicalSpace MeasureTheory Toggle
local notation "Ω" => ℕ → Bool
local notation "V" => Opens Ω
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale RandomOpens

abbrev ProperOpen := {x : X // x ≠ ⊤}

theorem envelop_proper (p : Piece) : ∃ u : ProperOpen, p.val ≤ openSub u.val := by
  by_contra k
  refine piece_proper p (top_unique (random_fitted _ _ fun u h => ?_))
  have e : u = ⊤ := Classical.byContradiction fun n => k ⟨⟨u,n⟩,h⟩
  rw [e,openSub_top]

theorem null_cof_le_proper : cof StreamNull ≤ cof ProperOpen := by
  have r (v : ProperOpen) : openSub v.val ≠ ⊤ := by
    intro e
    exact v.property (top_unique (openSub_le_openSub_iff.mp
      ((openSub_top (α := X)).le.trans e.ge)))
  choose E g using fun v => orbitHull_bounded (r v)
  apply le_cof_iff.mpr
  intro F h
  refine (Order.cof_le (s := E '' F) ?_).trans mk_image_le
  intro A
  obtain ⟨u,l⟩ := envelop_proper (orbitHull A)
  obtain ⟨v,m,e⟩ := h u
  exact ⟨_,Set.mem_image_of_mem _ m,g v A (l.trans (openSub_mono e))⟩

/-- Intersect all finite translates of an observable. A proper
observable has null intersection by the tail zero-one law. -/
theorem flip_piece (u : ProperOpen) :
    ∃ p : Piece, ∀ D : L, (∀ s : Finset ℕ, D ≤ openSub (flip (↑s) u.val)) → D ≤ p.val := by
  obtain ⟨U,h⟩ := randomMap_surjective u.val
  have n : cantorMeasure (U : Set Ω)ᶜ ≠ 0 := by
    intro z
    have g : randomMap ⊤ ≤ randomMap U := (randomMap_le_iff ⊤ U).mpr
      (measure_mono_null (fun _ k => k.2) z)
    exact u.property (top_unique (randomMap.map_top.ge.trans (g.trans h.le)))
  obtain ⟨s,a⟩ := exists_surjective_nat (Finset ℕ)
  let W (i : ℕ) := Opens.comap (bits (↑(s i))) U
  have z : cantorMeasure (ClosedNull.streams W) = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp (saturate_conull
      U.isOpen.measurableSet.compl n))
    intro x k
    change x ∉ saturate (U : Set Ω)ᶜ
    rw [saturate_eq]
    intro p
    obtain ⟨t,q⟩ := Set.mem_iUnion.mp p
    obtain ⟨i,rfl⟩ := a t
    exact q (Set.mem_iInter.mp k i)
  refine ⟨⟨ClosedNull.region W,(ClosedNull.region_mass W).trans z⟩,fun D g =>
    SigmaSublocale.le_iInf _ _ fun i => ?_⟩
  rw [← h] at g
  exact g (s i)

/-- The local step in the comparison. A failed inclusion of the
least dense part of a closed sublocale gives a surviving basic cut. -/
theorem flip_witness {b : ℕ → X} (basis : ∀ a v : X, (∀ i, b i ≤ a → b i ≤ v) → a ≤ v)
    (u : ProperOpen) :
    ∃ p : Piece, ∀ v : ProperOpen, p.val ≤ openSub v.val →
      ∃ (i : ℕ) (s : Finset ℕ), ¬ b i ≤ v.val ∧ flip (↑s) u.val ⊓ b i ≤ v.val := by
  obtain ⟨p,m⟩ := flip_piece u
  refine ⟨p,fun v l => ?_⟩
  by_contra r
  let D := clearCongr (SigmaIdeal.principal v.val)
  have g : D ≤ p.val := by
    apply m
    intro s
    apply (clear_principal_le_iff _ _).mpr
    intro a e
    apply basis
    intro i k
    by_contra z
    apply r
    change v.val ⊓ flip (↑s) u.val = (v.val ⊔ a) ⊓ flip (↑s) u.val at e
    refine ⟨i,s,z,?_⟩
    rw [inf_comm]
    exact (inf_le_inf_right _ (k.trans le_sup_right)).trans (e.ge.trans inf_le_left)
  have t := (le_open_iff_top_rel D _).mp (g.trans l)
  have d : D.rel ⊥ v.val := (clearCongr_rel_bot _ _).mpr (le_refl v.val)
  exact v.property (top_unique ((clearCongr_rel_bot _ _).mp (D.trans d (D.symm t))))

theorem proper_cofinality : cof ProperOpen = cof StreamNull := by
  classical
  refine le_antisymm ?_ null_cof_le_proper
  obtain ⟨F,h,q⟩ := exists_cof_eq Piece
  rw [null_cofinality] at q
  obtain ⟨b,test⟩ := random_basis
  choose v g using fun p : F => envelop_proper p.val
  choose w hw using fun (p : F) (i : ℕ) =>
    random_basis.principalIdeals.implication (b i) (v p).val
  let T := {z : F × ℕ × Finset ℕ // ¬ b z.2.1 ≤ (v z.1).val}
  have n (t : T) : flip (↑t.val.2.2) (w t.val.1 t.val.2.1) ≠ ⊤ := by
    intro e
    have l := (flip_twice (↑t.val.2.2) (w t.val.1 t.val.2.1)).le
    rw [e,SigmaFrameHom.map_top] at l
    have m := (hw _ _ _).mp l
    rw [top_inf_eq] at m
    exact t.property m
  let d : T → ProperOpen := fun t => ⟨_,n t⟩
  have co : IsCofinal (Set.range d) := by
    intro u
    obtain ⟨a,r⟩ := flip_witness test u
    obtain ⟨p,m,l⟩ := h a
    let i : F := ⟨p,m⟩
    obtain ⟨j,s,k,t⟩ := r (v i) (le_trans (show a.val ≤ p.val from l) (g i))
    let z : T := ⟨(i,j,s),k⟩
    exact ⟨_,Set.mem_range_self z,(flip_twice (↑s) u.val).ge.trans
      ((flip (↑s)).monotone ((hw i j _).mpr t))⟩
  refine (Order.cof_le co).trans (mk_range_le.trans ((mk_subtype_le _).trans ?_))
  have bnd := mk_le_aleph0_iff.mpr (inferInstance : Countable (ℕ × Finset ℕ))
  rw [mk_prod,lift_id,lift_id,q]
  exact (mul_le_mul_right bnd _).trans_eq
    (mul_aleph0_eq (aleph0_lt_nullAdd.le.trans nullAdd_le_cofinality))

end CantorSpace.NullPieces
end
