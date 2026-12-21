/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PatchFeasibility

/-! # Uniqueness outside a σ-finite cover

All freedom left by a fixed family of restrictions disappears exactly
when every region passing the two finite-price tests is covered by
countably many finite opens. This tests uniqueness of extensions
continuous on filtered families with one finite-price member.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation
open SigmaSublocale (openSub closedSub openSub_inf openSub_mono openSub_bot openSub_top)
open FiniteLaw
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X}
variable {A B : SigmaSublocale X}

namespace PatchFamily
variable (F : PatchFamily μ)

def Forced : Prop := ∀ A, μ.FiniteCompatible A → F.sum A ≠ ∞ → A ∈ μ.covered

variable {F} {ρ : Extensions μ}

theorem Matches.covered (m : F.Matches ρ) (k : A ∈ μ.covered) : ρ.val A = F.sum A := by
  rw [covered_price k,F.sum_apply]
  exact iSup_congr fun u => m u A

theorem Forced.equal (h : F.Forced) (m : F.Matches ρ) : ρ = F.greatest := by
  apply Subtype.ext
  apply SigmaValuation.ext
  intro A
  by_cases k : A ∈ μ.covered
  · exact (m.covered k).trans (F.value k).symm
  rw [F.infinite k]
  exact Classical.byContradiction fun bad => k (h A (compatible_of_finite ρ bad)
    (ne_top_of_le_ne_top bad (F.lower_bound m A)))

theorem forced_iff (F : PatchFamily μ) :
    F.Forced ↔ ∃! ρ : Extensions μ, F.Matches ρ := by
  refine ⟨fun h => ⟨F.greatest,F.recover,fun _ m => h.equal m⟩,?_⟩
  intro h A c f
  by_contra k
  have e := h.unique (F.admit_recovers c) F.recover
  exact f ((F.admit_self c).symm.trans (by rw [e,F.infinite k]))

theorem forced_of_cover (F : PatchFamily μ) [μ.IsSigmaFiniteValuation] : F.Forced :=
  fun _ _ _ => μ.covered_lower le_top ((covered_top_iff μ).mpr inferInstance)

end PatchFamily

namespace LocalImplications
variable (h : μ.LocalImplications)
include h

theorem agrees_locally (ρ : Extensions μ) (c : ρ.val.IsCocontinuousOnFinite) :
    h.system.Matches ρ := by
  intro u B
  have m := μ.covered_lower (inf_le_right : B ⊓ openSub u.val ≤ _) (covered_finite u.property)
  exact (h.agree ρ c m).trans (h.system.recover u B)

theorem feasible_iff :
    (∃ ρ : Extensions μ, ρ.val.IsCocontinuousOnFinite ∧ ρ.val A ≠ ∞) ↔
      μ.FiniteCompatible A ∧ h.system.sum A ≠ ∞ := by
  refine ⟨fun ⟨ρ,c,f⟩ => h.system.feasible_iff.mp ⟨ρ,h.agrees_locally ρ c,f⟩,?_⟩
  rintro ⟨m,f⟩
  exact ⟨_,h.system.admit_cocontinuous m (fun u => (h.patch u).cocontinuous),
    (h.system.admit_self m).trans_ne f⟩

theorem unique_iff :
    (∃! ρ : Extensions μ, ρ.val.IsCocontinuousOnFinite) ↔ h.system.Forced := by
  refine ⟨?_,fun k => ⟨_,h.cocontinuous,fun ρ c => k.equal (h.agrees_locally ρ c)⟩⟩
  intro u A m f
  obtain ⟨ρ,c,fin⟩ := h.feasible_iff.mpr ⟨m,f⟩
  by_contra bad
  exact fin (by rw [u.unique c h.cocontinuous,h.uncovered bad])

end LocalImplications

namespace StrictOnFinite
variable (s : μ.StrictOnFinite)
include s

theorem patch_carrier (u : μ.Patch) : (μ.patchLawAt u).carrier = openSub u.val := by
  refine le_antisymm (patch_support _) ?_
  intro a b r
  obtain ⟨l,k⟩ := ((μ.patchLawAt u).carrier_rel _ _).mp r
  have f (x) := ne_top_of_le_ne_top u.property (μ.mono (inf_le_left : u.val ⊓ x ≤ u.val))
  have j := s (u.val ⊓ (a ⊓ b)) _ (inf_le_inf_left _ inf_le_left) (f a) l.symm
  have t := s (u.val ⊓ (a ⊓ b)) _ (inf_le_inf_left _ inf_le_right) (f b) k.symm
  change a ⊓ u.val = b ⊓ u.val
  rw [inf_comm,← j,t,inf_comm]

theorem patch_cocontinuous (ρ : Extensions μ) (u : μ.Patch) :
    ((PatchFamily.ofExtension ρ).law u).IsCocontinuous := by
  apply (carrier_test (μ := μ.patchLawAt u) ((PatchFamily.ofExtension ρ).agrees u)).mpr
  rw [s.patch_carrier]
  change ρ.val (openSub u.val ⊓ openSub u.val) = μ (u.val ⊓ ⊤)
  rw [inf_idem,inf_top_eq]
  exact DFunLike.congr_fun ρ.property u.val

theorem unrestricted_iff : μ.LocalImplications ↔ Nonempty (Extensions μ) := by
  refine ⟨fun h => ⟨h.greatest⟩,?_⟩
  rintro ⟨ρ⟩
  exact (local_iff_exists μ).mpr ⟨_,(PatchFamily.ofExtension ρ).greatest.property,
    (PatchFamily.ofExtension ρ).greatest_cocontinuous (s.patch_cocontinuous ρ)⟩

theorem agrees_locally (h : μ.LocalImplications) (ρ : Extensions μ) : h.system.Matches ρ :=
  fun u => (FiniteLaw.cocontinuous_iff (μ := μ.patchLawAt u)
    ((PatchFamily.ofExtension ρ).agrees u)).mp (s.patch_cocontinuous ρ u)

theorem uniqueness (h : μ.LocalImplications) :
    Subsingleton (Extensions μ) ↔ h.system.Forced := by
  refine ⟨fun k => (h.system.forced_iff).mpr ⟨_,h.system.recover,
    fun _ _ => k.allEq _ _⟩,?_⟩
  exact fun f => ⟨fun ρ τ =>
    (f.equal (s.agrees_locally h ρ)).trans (f.equal (s.agrees_locally h τ)).symm⟩

end StrictOnFinite

end SigmaValuation
end
