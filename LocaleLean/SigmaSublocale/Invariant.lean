/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.SigmaSublocale.OfSet
import LocaleLean.Congruence.Selection
import Mathlib.Dynamics.Minimal

/-! # Sublocales invariant under a group of homeomorphisms

A homeomorphism acts on σ-sublocales by an order isomorphism
(`homeoIso`). A sublocale is `Invariant G` if every element of `G` fixes
it.

An action is minimal when every orbit is dense. For a countable group this
says exactly that every nonempty invariant sublocale is dense
(`isMinimal_iff`). All of them then contain the smallest dense
sublocale, so no two of them are disjoint, although two invariant *sets*
can be.
-/

open TopologicalSpace SigmaCompleteLattice

namespace SigmaSublocale
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem comapHom_symm_apply (e : X ≃ₜ Y) (U : Opens X) :
    comapHom (e : C(X, Y)) (comapHom (e.symm : C(Y, X)) U) = U := by
  apply Opens.ext
  ext x
  change e.symm (e x) ∈ U ↔ x ∈ U
  rw [e.symm_apply_apply]

/-- Along a homeomorphism the inverse image has an explicit congruence. -/
theorem pullback_homeo_rel (e : X ≃ₜ Y) (Z : SigmaSublocale (Opens Y)) {U V : Opens X} :
    (pullback (comapHom (e : C(X, Y))) Z).rel U V ↔
      Z.rel (comapHom (e.symm : C(Y, X)) U) (comapHom (e.symm : C(Y, X)) V) := by
  constructor
  · refine le_pullback_of_forall _ Z (directImage (comapHom (e.symm : C(Y, X))) Z)
      (fun A B h => ?_) U V
    change Z.rel _ _
    have k := comapHom_symm_apply e.symm
    rw [Homeomorph.symm_symm] at k
    rwa [k, k]
  · intro h
    have k := pullback_of_rel (comapHom (e : C(X, Y))) h
    rwa [comapHom_symm_apply, comapHom_symm_apply] at k

/-- A homeomorphism acts on sublocales by inverse image. -/
def homeoIso (e : X ≃ₜ Y) : SigmaSublocale (Opens Y) ≃o SigmaSublocale (Opens X) where
  toFun := pullback (comapHom (e : C(X, Y)))
  invFun := pullback (comapHom (e.symm : C(Y, X)))
  left_inv Z := by
    ext U V
    have k := comapHom_symm_apply e.symm
    rw [Homeomorph.symm_symm] at k
    rw [pullback_homeo_rel, pullback_homeo_rel, Homeomorph.symm_symm, k, k]
  right_inv Z := by
    ext U V
    rw [pullback_homeo_rel, pullback_homeo_rel, Homeomorph.symm_symm, comapHom_symm_apply,
      comapHom_symm_apply]
  map_rel_iff' {Z W} := by
    refine ⟨fun h A B r => ?_, fun h => pullback_mono _ h⟩
    have k := comapHom_symm_apply e.symm
    rw [Homeomorph.symm_symm] at k
    have l := (pullback_homeo_rel e Z).mp (h _ _ (pullback_of_rel _ r))
    rwa [k, k] at l

theorem homeoIso_rel (e : X ≃ₜ Y) (Z : SigmaSublocale (Opens Y)) {U V : Opens X} :
    (homeoIso e Z).rel U V ↔
      Z.rel (comapHom (e.symm : C(Y, X)) U) (comapHom (e.symm : C(Y, X)) V) :=
  pullback_homeo_rel e Z

theorem homeoIso_openSub (e : X ≃ₜ Y) (U : Opens Y) :
    homeoIso e (openSub U) = openSub (comapHom (e : C(X, Y)) U) := pullback_openSub _ U

theorem homeoIso_ofSet (e : X ≃ₜ Y) (S : Set Y) : homeoIso e (ofSet S) = ofSet (e ⁻¹' S) :=
  pullback_ofSet e S

/-- Density is preserved by homeomorphisms. -/
theorem homeoIso_isDense (e : X ≃ₜ Y) {Z : SigmaSublocale (Opens Y)} (h : IsDense Z) :
    IsDense (homeoIso e Z) := fun U r => by
  have k := h _ ((homeoIso_rel e Z).mp r)
  rw [← comapHom_symm_apply e U, k]
  exact SigmaFrameHom.map_bot _

theorem isDense_ofSet_iff {S : Set X} : IsDense (ofSet S) ↔ Dense S := by
  refine ⟨fun h => dense_iff_inter_open.mpr fun U o ne => ?_, ofSet_isDense⟩
  by_contra empty
  have e := h ⟨U, o⟩ fun x hx => ⟨False.elim, fun hU => empty ⟨x, hU, hx⟩⟩
  obtain ⟨x, hx⟩ := ne
  exact (e ▸ (show x ∈ (⟨U, o⟩ : Opens X) from hx) : x ∈ (⊥ : Opens X))

section Action
variable (G : Type*) [Group G] [MulAction G X] [ContinuousConstSMul G X]

/-- A sublocale fixed by every element of an additive group of homeomorphisms. -/
def AddInvariant (G : Type*) [AddGroup G] [AddAction G X] [ContinuousConstVAdd G X]
    (Z : SigmaSublocale (Opens X)) : Prop :=
  ∀ g : G, homeoIso (Homeomorph.vadd g) Z = Z

/-- A sublocale fixed by every element of a group of homeomorphisms. -/
@[to_additive existing AddInvariant]
def Invariant (Z : SigmaSublocale (Opens X)) : Prop :=
  ∀ g : G, homeoIso (Homeomorph.smul g) Z = Z

variable {G}

@[to_additive]
theorem homeoIso_smul_smul (g h : G) (Z : SigmaSublocale (Opens X)) :
    homeoIso (Homeomorph.smul g) (homeoIso (Homeomorph.smul h) Z) =
      homeoIso (Homeomorph.smul (h * g)) Z := by
  change pullback _ (pullback _ Z) = pullback _ Z
  rw [← pullback_comp]
  congr 1
  apply DFunLike.ext
  intro U
  apply Opens.ext
  ext x
  change h • g • x ∈ U ↔ (h * g) • x ∈ U
  rw [mul_smul]

/-- One inequality for every group element suffices. -/
@[to_additive addInvariant_of_le]
theorem invariant_of_le {Z : SigmaSublocale (Opens X)}
    (h : ∀ g : G, Z ≤ homeoIso (Homeomorph.smul g) Z) : Invariant G Z := by
  refine fun g => le_antisymm ?_ (h g)
  have k := (homeoIso (Homeomorph.smul g)).monotone (h g⁻¹)
  rw [homeoIso_smul_smul, inv_mul_cancel] at k
  refine k.trans_eq ?_
  change pullback _ Z = Z
  convert pullback_id Z
  apply DFunLike.ext
  intro U
  apply Opens.ext
  ext x
  change (1 : G) • x ∈ U ↔ x ∈ U
  rw [one_smul]

@[to_additive]
theorem Invariant.iInf {ι : Sort*} {Z : ι → SigmaSublocale (Opens X)}
    (h : ∀ i, Invariant G (Z i)) : Invariant G (⨅ i, Z i) := fun g => by
  rw [OrderIso.map_iInf]
  exact iInf_congr fun i => h i g

@[to_additive]
theorem Invariant.iSup {ι : Sort*} {Z : ι → SigmaSublocale (Opens X)}
    (h : ∀ i, Invariant G (Z i)) : Invariant G (⨆ i, Z i) := fun g => by
  rw [OrderIso.map_iSup]
  exact iSup_congr fun i => h i g

/-- The join of all translates is invariant. -/
@[to_additive addInvariant_iSup_translates]
theorem invariant_iSup_translates (Z : SigmaSublocale (Opens X)) :
    Invariant G (⨆ g : G, homeoIso (Homeomorph.smul g) Z) := fun g => by
  rw [OrderIso.map_iSup]
  simp only [homeoIso_smul_smul]
  exact (Equiv.mulRight g).iSup_comp (g := fun h => homeoIso (Homeomorph.smul h) Z)

@[to_additive addInvariant_ofSet]
theorem invariant_ofSet {S : Set X} (h : ∀ g : G, (g • ·) ⁻¹' S = S) :
    Invariant G (ofSet S) := fun g =>
  (homeoIso_ofSet _ S).trans (congrArg ofSet (h g))

/-- The smallest dense sublocale is invariant under every group of homeomorphisms. -/
@[to_additive addInvariant_densestSub]
theorem invariant_densestSub : Invariant G (densestSub : SigmaSublocale (Opens X)) :=
  invariant_of_le fun _ => le_densestSub (homeoIso_isDense _ densestSub_isDense)

/-- Under a minimal action an invariant sublocale is empty or dense. -/
@[to_additive]
theorem Invariant.isDense [Countable G] [MulAction.IsMinimal G X] {Z : SigmaSublocale (Opens X)}
    (inv : Invariant G Z) (ne : Z ≠ ⊥) : IsDense Z := by
  intro U h
  by_contra hU
  obtain ⟨s, onto⟩ := exists_surjective_nat G
  have rel (g : G) : Z.rel ⊥ (comapHom ((Homeomorph.smul g : X ≃ₜ X) : C(X, X)) U) := by
    have k := pullback_of_rel (comapHom ((Homeomorph.smul g : X ≃ₜ X) : C(X, X))) h
    rw [SigmaFrameHom.map_bot] at k
    rw [← inv g]
    exact k
  have cover : σSup (fun n => comapHom ((Homeomorph.smul (s n) : X ≃ₜ X) : C(X, X)) U) = ⊤ := by
    apply Opens.ext
    ext x
    refine iff_of_true (mem_σSup.mpr ?_) trivial
    obtain ⟨g, hg⟩ := U.isOpen.exists_smul_mem G x ((Opens.ne_bot_iff_nonempty U).mp hU)
    obtain ⟨n, rfl⟩ := onto g
    exact ⟨n, hg⟩
  have all := Z.σSup_congr fun n => rel (s n)
  rw [cover] at all
  have bot : σSup (fun _ : ℕ => (⊥ : Opens X)) = ⊥ :=
    le_antisymm (σSup_le _ _ fun _ => le_rfl) bot_le
  rw [bot] at all
  refine ne (bot_unique fun A B _ => ?_)
  have k (A : Opens X) : Z.rel ⊥ A := by
    have l := Z.inf_congr all (Z.refl A)
    rwa [bot_inf_eq, top_inf_eq] at l
  exact Z.trans (Z.symm (k A)) (k B)

/-- A countable action is minimal exactly when every nonempty invariant
sublocale is dense. -/
@[to_additive isMinimal_vadd_iff]
theorem isMinimal_iff [Countable G] : MulAction.IsMinimal G X ↔
    ∀ Z : SigmaSublocale (Opens X), Invariant G Z → Z ≠ ⊥ → IsDense Z := by
  refine ⟨fun _ Z inv ne => inv.isDense ne, fun h => ⟨fun x => ?_⟩⟩
  refine isDense_ofSet_iff.mp (h _ (invariant_ofSet fun g => ?_) fun e => ?_)
  · ext y
    refine ⟨fun ⟨k, hk⟩ => ⟨g⁻¹ * k, ?_⟩, fun ⟨k, hk⟩ => ⟨g * k, ?_⟩⟩
    · change (g⁻¹ * k) • x = y
      rw [mul_smul, show k • x = g • y from hk, inv_smul_smul]
    · change (g * k) • x = g • y
      rw [mul_smul, show k • x = y from hk]
  · have k : (ofSet (MulAction.orbit G x)).rel ⊥ ⊤ := by rw [e]; trivial
    exact (k x (MulAction.mem_orbit_self x)).mpr trivial

/-- **The smallest dense sublocale is the least nonempty invariant one.** -/
@[to_additive isLeast_densestSub_vadd]
theorem isLeast_densestSub [Nonempty X] [Countable G] [MulAction.IsMinimal G X] :
    IsLeast {Z : SigmaSublocale (Opens X) | Invariant G Z ∧ Z ≠ ⊥} densestSub := by
  refine ⟨⟨invariant_densestSub, fun e => ?_⟩, fun Z h => le_densestSub (h.1.isDense h.2)⟩
  have t : (⊤ : Opens X) = ⊥ := densestSub_isDense.eq_bot (by rw [e]; trivial)
  obtain ⟨x⟩ := ‹Nonempty X›
  exact (t ▸ (trivial : x ∈ (⊤ : Opens X)) : x ∈ (⊥ : Opens X))

end Action
end SigmaSublocale
