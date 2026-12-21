/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RegularBands
import LocaleLean.Integration.BandPrices

/-! # Which region information is exactly the probability band algebra?

Countable joins are preserved by the map to bands iff every finite
law has a cocontinuous extension. In the presence of a faithful law
this is equivalent to the regular regions mapping onto all bands.
The regular quotient in this case is recovered from fair mixing alone.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
variable {X : Type*} [SigmaFrame X]
  {μ ν ρ τ : FiniteLaw X} {A B : SigmaSublocale X}
open Order
namespace Band

theorem universal_iff_countable :
    UniversalExtension X ↔ ∀ f : ℕ → SigmaSublocale X,
      ofRegion (σSup f) = σSup (fun i => ofRegion (f i)) := by
  constructor
  · intro h f
    apply compl_injective
    apply SetLike.ext
    intro μ
    rw [mem_region_compl,← bandLaw_zero,μ.bandLaw.val.zero_σSup]
    simp only [region_price]
    let ρ := (h μ).extension
    change ρ (σSup f) = 0 ↔ ∀ n, ρ (f n) = 0
    refine ⟨fun z n => bot_unique ((ρ.mono (le_σSup _ n)).trans_eq z),fun z => ?_⟩
    rw [σSup_eq_σSup_partialSup,ρ.σcontinuous (partialSup_mono _)]
    apply bot_unique
    apply iSup_le
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [partialSup_succ]
      exact (ρ.map_sup _ _).trans (by rw [z,zero_add]; exact ih)
  intro k μ
  apply (boolean_iff_tests μ).mpr
  intro f m _
  simp only [← region_price,k]
  exact μ.bandLaw.val.σcontinuous (region_map.mono.comp m)

theorem universal_iff_double (cc : ComplementedCCC (SigmaSublocale X)) :
    UniversalExtension X ↔ ∀ A : SigmaSublocale X, ofRegion (￢￢A) = ofRegion A := by
  refine ⟨fun h A => ext_mass fun μ => ?_,fun k μ => (boolean_iff_regular cc).mpr fun A => ?_⟩
  · rw [region_price,region_price,(h μ).regular cc]
  rw [← region_price,k,region_price]

abbrev RegularRegion (X : Type*) [SigmaFrame X] :=
  {A : SigmaSublocale X // ￢￢A = A}

variable (f : Random.IsFaithful μ.val)
include f

theorem le_double (k : ofRegion A ≤ ofRegion B) : ￢￢A ≤ ￢￢B :=
  (basis_regions X).regular_le.mpr fun _ l c =>
    (μ.carrier_of_complemented f c).ge.trans
      (mem_region.mp (k (mem_region.mpr ((μ.carrier_of_complemented f c).le.trans l))))

def regularEmbedding (f : Random.IsFaithful μ.val) : RegularRegion X ↪o Band X where
  toFun A := ofRegion A.val
  inj' := by
    intro A B e
    apply Subtype.ext
    have k := le_antisymm (le_double f e.le) (le_double f e.ge)
    rwa [A.property,B.property] at k
  map_rel_iff' := by
    intro A B
    refine ⟨fun k => ?_,fun l => region_map.mono l⟩
    exact A.property.ge.trans ((le_double f k).trans B.property.le)

theorem surjective_iff :
    Function.Surjective (regularEmbedding f) ↔ UniversalExtension X := by
  constructor
  · intro s ν
    apply ν.boolean_of_rare
    intro A r
    obtain ⟨B,e⟩ := s (ofRegion A)
    have l := le_double f e.le
    rw [rare_iff_double.mp r] at l
    have z := bot_unique (B.property.ge.trans l)
    change ofRegion B.val = _ at e
    rw [z,region_map.map_bot] at e
    rw [← region_price,← e,bot]
  intro u U
  have t : principal μ = ⊤ := top_unique fun ν _ => mem_principal.mpr
    ((ac_iff_carrier u).mpr (le_top.trans ((carrier_top μ).mpr f).ge))
  have b := restrict_carrier (complemented_ccc f) (u μ) (show U ≤ principal μ by rw [t]; simp)
  rw [t,inf_top_eq] at b
  exact ⟨⟨_,((u μ).down (U.restrict_le μ)).regular_carrier (complemented_ccc f)⟩,b⟩

def regularBands (f : Random.IsFaithful μ.val) (u : UniversalExtension X) :
    RegularRegion X ≃o Band X :=
  OrderIso.ofSurjective (regularEmbedding f) ((surjective_iff f).mpr u)

theorem region_le_iff (u : UniversalExtension X) :
    ofRegion A ≤ ofRegion B ↔ ￢￢A ≤ ￢￢B := by
  refine ⟨le_double f,fun l => ?_⟩
  have k := (universal_iff_double (complemented_ccc f)).mp u
  exact (k A).ge.trans ((region_map.mono l).trans (k B).le)

theorem region_eq_iff (u : UniversalExtension X) :
    ofRegion A = ofRegion B ↔ ￢￢A = ￢￢B := by
  rw [le_antisymm_iff,region_le_iff f u,region_le_iff f u,le_antisymm_iff.symm]

end Band
end SigmaValuation.FiniteLaw
end

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice NullMixtures
noncomputable section

namespace ProbabilityLaw
open FiniteLaw
variable {X : Type*} [SigmaFrame X] {p q r : ProbabilityLaw X}
  {W : Set (ProbabilityLaw X)} {μ ν : FiniteLaw X}

def regularFaces (f : Random.IsFaithful μ.val) (u : UniversalExtension X) :
    Band.RegularRegion X ≃o Faces (mix (L := X)) :=
  (Band.regularBands f u).trans (faceIso X)

theorem regularFaces_apply (f : Random.IsFaithful μ.val) (u : UniversalExtension X)
    (A : Band.RegularRegion X) :
    (regularFaces f u A).val = {q | q.finite.carrier ≤ A.val} := rfl

theorem regularFaces_price (f : Random.IsFaithful μ.val) (u : UniversalExtension X)
    (A : Band.RegularRegion X) (p : ProbabilityLaw X) :
    mass mix (regularFaces f u A).val p = (p.finite.price A.val).toReal :=
  mass_region A.val p

end ProbabilityLaw
end
