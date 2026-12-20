/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.SingularTests

/-! # Cofinality of the countable subsets at relevant cardinals -/

open Cardinal
universe u
noncomputable section
namespace Order
variable {P : Type u} [PartialOrder P] {ι : Type u} {κ : Cardinal.{u}}
namespace CountableSubsets

theorem directed : CountableLowerBounds (CountableSubsets ι)ᵒᵈ := by
  intro S h
  have := h.to_subtype
  let u (i : S) := i.val.ofDual.val
  exact ⟨OrderDual.toDual ⟨⋃ i, u i,Set.countable_iUnion fun i => i.val.ofDual.property⟩,
    fun i m => Set.subset_iUnion u (⟨i,m⟩ : S)⟩

theorem cofinality_countable (a : #ι ≤ ℵ₀) : cof (CountableSubsets ι) = 1 := by
  have := mk_le_aleph0_iff.mp a
  exact cof_eq_one_iff.mpr ⟨⟨_,Set.countable_univ⟩,fun _ => Set.subset_univ _⟩

theorem cofinality_lower (a : ℵ₀ < #ι) : #ι ≤ cof (CountableSubsets ι) := by
  apply le_cof_iff.mpr
  intro S h
  let f (x : S) := x.val.val
  have e : (⋃ x, f x) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro i
    obtain ⟨x,m,l⟩ := h ⟨{i},Set.countable_singleton _⟩
    exact Set.mem_iUnion.mpr ⟨⟨x,m⟩,l (Set.mem_singleton i)⟩
  have v : (⨆ x, #(f x)) ≤ ℵ₀ :=
    ciSup_le' fun x => mk_le_aleph0_iff.mpr x.val.property
  have k := (mk_iUnion_le f).trans ((mul_le_mul' le_rfl v).trans
    (mul_le_max_of_aleph0_le_right le_rfl))
  rw [e,mk_univ] at k
  exact (le_max_iff.mp k).resolve_right a.not_ge

theorem strict (a : ℵ₀ < #ι) (d : (#ι).ord.cof ≤ ℵ₀) :
    #ι < cof (CountableSubsets ι) := by
  have g := cofinality_lower a
  apply g.lt_of_ne
  intro e
  have k : ℵ₀ < (cof (CountableSubsets ι)).ord.cof :=
    (directed (ι := ι)).large (a.le.trans g)
  exact k.not_ge (e ▸ d)

theorem cofinality_first (a : #ι = ℵ₁) : cof (CountableSubsets ι) = ℵ₁ := by
  let κ : Cardinal.{u} := ℵ₁
  have e : #κ.ord.ToType = #ι := (mk_ord_toType _).trans a.symm
  obtain ⟨f⟩ := Cardinal.eq.mp e
  have h (i : κ.ord.ToType) : (Set.Iic i).Countable :=
    mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp (initial_segment κ aleph0_lt_aleph_one.le i))
  let g (i : κ.ord.ToType) : CountableSubsets ι := ⟨_,(h i).image f⟩
  have v : IsCofinal (Set.range g) := by
    intro S
    have t : ¬ IsCofinal (f.symm '' S.val) := by
      intro k
      have w := (cof_le k).trans (mk_le_aleph0_iff.mpr (S.property.image f.symm))
      rw [Ordinal.cof_toType,show κ = ℵ₁ from rfl,isRegular_aleph_one.cof_ord] at w
      exact aleph0_lt_aleph_one.not_ge w
    obtain ⟨i,l⟩ := not_isCofinal_iff.mp t
    exact ⟨_,Set.mem_range_self i,fun x m =>
      ⟨_,(l _ (Set.mem_image_of_mem f.symm m)).le,f.apply_symm_apply x⟩⟩
  exact le_antisymm ((cof_le v).trans (mk_range_le.trans (e.le.trans a.le)))
    (a.ge.trans (cofinality_lower (aleph0_lt_aleph_one.trans_eq a.symm)))

theorem size_real (a : #ι = 𝔠) : #(CountableSubsets ι) ≤ 𝔠 := by
  let f (s : ℕ → Option ι) : CountableSubsets ι :=
    ⟨_,(Set.countable_range s).preimage (Option.some_injective ι)⟩
  have o : Function.Surjective f := by
    intro S
    obtain ⟨s,h⟩ := ((S.property.image some).insert none).exists_eq_range
      (Set.insert_nonempty _ _)
    refine ⟨s,Subtype.ext ?_⟩
    change some ⁻¹' Set.range s = S.val
    rw [← h]
    ext i
    simp
  apply (mk_le_of_surjective o).trans
  simp only [mk_arrow,mk_option,a,mk_nat,lift_aleph0,lift_uzero]
  rw [add_one_eq aleph0_le_continuum,continuum_power_aleph0]

theorem cofinality_real (a : #ι = 𝔠) : cof (CountableSubsets ι) = 𝔠 :=
  le_antisymm ((cof_le_cardinalMk _).trans (size_real a))
    (a.ge.trans (cofinality_lower (aleph0_lt_continuum.trans_eq a.symm)))

end CountableSubsets
end Order
end
