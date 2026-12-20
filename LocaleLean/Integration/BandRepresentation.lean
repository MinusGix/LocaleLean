/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.BandCongruence

/-! # Finite laws are the continuous finite measures on their bands

Principal bands are complements of directed joins of bands of null
regions. Every band is a directed join of principal bands. Together
these two formulas give uniqueness of the continuous extension.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
variable {X : Type*} [SigmaFrame X]
  {μ ν ρ τ : FiniteLaw X} {A B : SigmaSublocale X}
namespace Band
variable {U V : Band X}

def principal (μ : FiniteLaw X) := generate {μ}

theorem principal_le : principal μ ≤ U ↔ μ ∈ U := single_le

theorem mem_principal : ν ∈ principal μ ↔ ν.AC μ := mem_band_iff

theorem principal_mono (l : μ ≤ ν) : principal μ ≤ principal ν :=
  principal_le.mpr (mem_principal.mpr (AC.of_le l))

theorem principal_add (μ ν : FiniteLaw X) :
    principal (μ + ν) = principal μ ⊔ principal ν :=
  le_antisymm (principal_le.mpr
    (add (principal_le.mp le_sup_left) (principal_le.mp le_sup_right)))
    (sup_le (principal_mono (le_sum _ _))
      (principal_mono ((le_sum _ _).trans (add_comm _ _).le)))

def nullBands (μ : FiniteLaw X) := ofRegion '' {A | μ.price A = 0}

theorem nullBands_ne (μ : FiniteLaw X) : (nullBands μ).Nonempty :=
  ⟨_,Set.mem_image_of_mem _ μ.price_bot⟩

theorem nullBands_dir (μ : FiniteLaw X) : DirectedOn (· ≤ ·) (nullBands μ) := by
  rintro _ ⟨A,z,rfl⟩ _ ⟨B,t,rfl⟩
  refine ⟨_,⟨A ⊔ B,?_,rfl⟩,region_map.mono le_sup_left,region_map.mono le_sup_right⟩
  have e := μ.price_modular A B
  rw [show μ.price A = 0 from z,show μ.price B = 0 from t,add_zero] at e
  exact (add_eq_zero.mp e.symm).1

theorem principal_compl (μ : FiniteLaw X) :
    (principal μ)ᶜ = sSup (nullBands μ) := by
  apply compl_injective
  rw [compl_compl]
  apply SetLike.ext
  intro ν
  rw [mem_principal,compl_sSup,← single_le,le_iInf₂_iff]
  simp only [nullBands,Set.forall_mem_image,single_le,mem_region_compl]
  rfl

def principals (U : Band X) := principal '' U.carrier

theorem principals_ne (U : Band X) : U.principals.Nonempty :=
  ⟨_,Set.mem_image_of_mem _ (zero U)⟩

theorem principals_dir (U : Band X) : DirectedOn (· ≤ ·) U.principals := by
  rintro _ ⟨μ,h,rfl⟩ _ ⟨ν,k,rfl⟩
  exact ⟨_,⟨μ + ν,add h k,principal_add μ ν⟩,le_sup_left,le_sup_right⟩

theorem sup_principals (U : Band X) : sSup U.principals = U := by
  refine le_antisymm (sSup_le ?_) (fun μ h =>
    principal_le.mp (le_sSup (Set.mem_image_of_mem _ h)))
  rintro _ ⟨μ,h,rfl⟩
  exact principal_le.mpr h

theorem normal_ext {θ η : FiniteLaw (Band X)} (c : θ.val.IsContinuous) (d : η.val.IsContinuous)
    (h : ∀ A, θ (ofRegion A) = η (ofRegion A)) : θ = η := by
  have t : θ ⊤ = η ⊤ := by simpa only [region_map.map_top] using h ⊤
  have eq (μ : FiniteLaw X) : θ (principal μ) = η (principal μ) := by
    rw [← sub_compl θ,← sub_compl η,t,principal_compl,c _ (nullBands_dir μ) (nullBands_ne μ),
      d _ (nullBands_dir μ) (nullBands_ne μ)]
    apply congrArg (η ⊤ - ·)
    apply iSup_congr
    intro V
    apply iSup_congr
    rintro ⟨A,_,rfl⟩
    exact h A
  ext U
  rw [← sup_principals U,c _ U.principals_dir U.principals_ne,
    d _ U.principals_dir U.principals_ne]
  apply iSup_congr
  intro V
  apply iSup_congr
  rintro ⟨μ,_,rfl⟩
  exact eq μ

theorem normal_unique (θ : FiniteLaw (Band X)) (c : θ.val.IsContinuous) :
    (θ.pushAlong (observations X)).bandLaw = θ :=
  normal_ext (bandLaw_continuous _) c (fun A => (region_price _ _).trans (trace_region c A))

end Band

theorem bandLaw_le : μ.bandLaw ≤ ν.bandLaw ↔ μ ≤ ν := by
  constructor
  · intro h
    obtain ⟨θ,e⟩ := le_iff_exists.mp h
    apply le_iff_exists.mpr
    exact ⟨θ.pushAlong (Band.observations X),by
      simpa only [pushAlong_add,Band.trace_bandLaw] using
        congrArg (fun η : FiniteLaw (Band X) => η.pushAlong (Band.observations X)) e⟩
  intro h
  obtain ⟨τ,rfl⟩ := le_iff_exists.mp h
  rw [bandLaw_add]
  exact le_sum _ _

def bandIso (X : Type*) [SigmaFrame X] :
    FiniteLaw X ≃o {θ : FiniteLaw (Band X) // θ.val.IsContinuous} where
  toFun μ := ⟨_,μ.bandLaw_continuous⟩
  invFun θ := θ.val.pushAlong (Band.observations X)
  left_inv := Band.trace_bandLaw
  right_inv θ := Subtype.ext (Band.normal_unique _ θ.property)
  map_rel_iff' := bandLaw_le

end SigmaValuation.FiniteLaw
end
