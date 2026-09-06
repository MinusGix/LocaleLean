/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.KSpace
import LocaleLean.Congruence.Spatial

/-!
# Manuell §1.4 — the `Σ ⊣ Ω` adjunction: hom-set bijection and spatiality

Given the objects, morphisms, unit and counit built in `LocaleLean/KSpace.lean`,
this file packages the adjunction's hom-set bijection

  `KSpaceMap X (Σα) ≃ (α →σ ΩX)`

and connects σ-frame-hom injectivity of the unit `σ_L` to Manuell's
`IsSpatialσFrame`.

## Main results

* `Sigma.homEquiv` — the Σ ⊣ Ω hom-set bijection.
* `Sigma.unitHom_injective_iff` — `σ_L` is injective iff `α` is spatial in
  Manuell's sense.

## References

* Manuell, *Congruence frames of frames and κ-frames*, §1.4; Prop 4.5.
-/

universe u

namespace Sigma

variable {α : Type u} [SigmaFrame α] {X : KSpace.{u}}

/-! ### Hom-set bijection `KSpaceMap X (Σα) ≃ (α →σ ΩX)` -/

/-- Forward half: a continuous κ-map `f : X → Σα` induces `a ↦ f⁻¹(U_a)` as a
σ-frame hom `α →σ ΩX`. This is `Ωf ∘ σ_α`. -/
noncomputable def homForward (f : KSpaceMap X (Sigma.toKSpace α)) :
    α →σ X.Opens :=
  (KSpaceMap.Omega f).comp unitHom

/-- Inverse half: a σ-frame hom `h : α →σ ΩX` induces a κ-map by sending
`x : X` to the point `a ↦ x ∈ h a`. -/
noncomputable def homInverse (h : α →σ X.Opens) : KSpaceMap X (Sigma.toKSpace α) where
  toFun (x : X.carrier) := (KSpace.pointAt X x).comp h
  preimage_mem := by
    rintro _ ⟨a, rfl⟩
    change (h a : Set X.carrier) ∈ X.opens
    exact (h a).2

/-- **Σ ⊣ Ω hom-set bijection.** -/
noncomputable def homEquiv : KSpaceMap X (Sigma.toKSpace α) ≃ (α →σ X.Opens) where
  toFun := homForward
  invFun := homInverse
  left_inv f := by
    apply KSpaceMap.ext
    intro x
    apply SigmaFrameHom.ext
    intro a
    rfl
  right_inv h := by
    apply SigmaFrameHom.ext
    intro a
    apply SetLike.coe_injective
    rfl

/-! ### Injectivity of the unit ↔ spatiality -/

/-- A `SigmaFrameHomClass` map that is injective is order-reflecting. -/
private theorem sigmaFrameHom_le_iff_of_injective
    {β γ : Type u} [SigmaFrame β] [SigmaFrame γ] (f : β →σ γ)
    (hf : Function.Injective f) {a b : β} : f a ≤ f b ↔ a ≤ b := by
  refine ⟨fun h => ?_, fun h => f.monotone h⟩
  -- `f a ≤ f b` → `f (a ⊓ b) = f a ⊓ f b = f a`; injectivity gives `a ⊓ b = a`.
  have : f (a ⊓ b) = f a := by rw [map_inf, inf_eq_left.mpr h]
  have : a ⊓ b = a := hf this
  exact inf_eq_left.mp this

/-- Under injectivity of `unitHom = σ_L`, `a ∈ P` (prime) iff the
corresponding point `pointOfPrime P hP` falsifies `a`. -/
private theorem mem_prime_iff_not_pointOfPrime (P : SigmaIdeal α)
    (hP : P.IsPrime) (a : α) :
    a ∈ P ↔ ¬ pointOfPrime P hP a := by
  simp [pointOfPrime_apply]

/-- **Spatiality implies `σ_L` injective.** -/
theorem unitHom_injective_of_spatial (h : IsSpatialσFrame α) :
    Function.Injective (unitHom (α := α)) := by
  intro a b hab
  -- `unitHom a = unitHom b` ↔ `basicOpen α a = basicOpen α b`
  --             ↔ `∀ p : Point α, p a ↔ p b`
  --             ↔ `∀ P prime, a ∈ P ↔ b ∈ P`.
  have hsub : ∀ (P : SigmaIdeal α), P.IsPrime → (a ∈ P ↔ b ∈ P) := by
    intro P hP
    have hpt : (¬ a ∈ P) ↔ (¬ b ∈ P) := by
      have heq := congrArg (fun U : (Sigma.toKSpace α).Opens =>
        pointOfPrime P hP ∈ (U.1 : Set (Point α))) hab
      -- `heq : pointOfPrime P hP ∈ basicOpen α a ↔ ... basicOpen α b`.
      rw [eq_iff_iff] at heq
      change (pointOfPrime P hP a ↔ pointOfPrime P hP b) at heq
      simpa only [pointOfPrime_apply] using heq
    classical
    exact ⟨fun hx => Classical.byContradiction fun hb => hpt.mpr hb hx,
           fun hx => Classical.byContradiction fun ha => hpt.mp ha hx⟩
  apply le_antisymm
  · refine (h.mem_forall_prime_iff_le b a).mp ?_
    intro P hP hPb
    have hbP : b ∈ P := hPb (SigmaIdeal.self_mem_principal b)
    exact (hsub P hP).mpr hbP
  · refine (h.mem_forall_prime_iff_le a b).mp ?_
    intro P hP hPa
    have haP : a ∈ P := hPa (SigmaIdeal.self_mem_principal a)
    exact (hsub P hP).mp haP

/-- **`σ_L` injective implies spatial.** Converse of
`unitHom_injective_of_spatial`, giving Manuell Lemma 4.4 in full. -/
theorem spatial_of_unitHom_injective
    (hinj : Function.Injective (unitHom (α := α))) :
    IsSpatialσFrame α := by
  intro a
  apply le_antisymm
  · -- `principal a ≤ sInf {P prime | principal a ≤ P}`: every such P contains a.
    refine le_sInf ?_
    rintro P ⟨_, hPa⟩
    exact hPa
  · -- For the reverse, use the order-reflecting property of the injective σ-frame hom.
    intro x hx
    rw [SigmaIdeal.mem_principal]
    -- We show `x ≤ a` via `sigmaFrameHom_le_iff_of_injective` applied to unitHom,
    -- reduced to: every prime P with `a ∈ P` has `x ∈ P`.
    refine (sigmaFrameHom_le_iff_of_injective unitHom hinj).mp ?_
    -- Goal: `unitHom x ≤ unitHom a`, i.e., `basicOpen α x ⊆ basicOpen α a`.
    intro f hfx
    change Point α at f
    -- `f : Point α` with `f x`; suppose `f a` fails, then `a ∈ kernel f` (prime).
    -- `hx` applied to `kernel f` gives `x ∈ kernel f`, contradicting `f x`.
    by_contra hfa
    have hker_prime := Point.kernel_isPrime f
    have hprinc_le : SigmaIdeal.principal a ≤ Point.kernel f := by
      intro y hy
      rw [SigmaIdeal.mem_principal] at hy
      rw [Point.mem_kernel]
      intro hfy
      exact hfa (f.monotone hy hfy)
    have hx_mem : x ∈ Point.kernel f := by
      have := hx (I := Point.kernel f)
      simp only [Set.mem_setOf_eq] at this
      exact this ⟨hker_prime, hprinc_le⟩
    exact (Point.mem_kernel.mp hx_mem) hfx

/-- **Manuell Lemma 4.4** (full equivalence): `σ_L` is injective iff `α` is
spatial. -/
theorem unitHom_injective_iff :
    Function.Injective (unitHom (α := α)) ↔ IsSpatialσFrame α :=
  ⟨spatial_of_unitHom_injective, unitHom_injective_of_spatial⟩

end Sigma

/-! ### Sobriety: `Σα` is always sober -/

/-- A κ-space `X` is **sober** if the counit `ε_X : X → ΣΩX` is a bijection.
Equivalently, every σ-frame hom `ΩX →σ Prop` arises as `pointAt x` for a unique
`x : X`. -/
def KSpace.IsSober (X : KSpace.{u}) : Prop :=
  Function.Bijective (fun x : X.carrier => KSpace.counit X x)

namespace Sigma

variable (α : Type u) [SigmaFrame α]

/-- **`Σα` is sober.** The counit `ε_{Σα} : Σα → ΣΩΣα` is a bijection: every
σ-frame hom `ΩΣα →σ Prop` arises from precomposing `σ_α` into a point. -/
theorem toKSpace_isSober : (Sigma.toKSpace α).IsSober := by
  refine ⟨?_, ?_⟩
  · -- Injectivity
    intro q₁ q₂ h
    let q₁' : Point α := q₁
    let q₂' : Point α := q₂
    apply SigmaFrameHom.ext (f := q₁') (g := q₂')
    intro a
    -- Extract pointwise equality from `h` via `SigmaFrameHom.ext_iff`.
    have hext : ∀ V, (KSpace.pointAt (Sigma.toKSpace α) q₁') V =
                     (KSpace.pointAt (Sigma.toKSpace α) q₂') V := by
      intro V
      exact congrArg (fun (f : Point _) => f V) h
    have key := hext (basicOpenInOpens a)
    change (q₁' a) = (q₂' a) at key
    exact key
  · -- Surjectivity
    intro p
    refine ⟨(p.comp unitHom : Point α), ?_⟩
    apply SigmaFrameHom.ext
    intro V
    obtain ⟨a, ha⟩ := V.2
    have hV : V = basicOpenInOpens a := Subtype.ext ha.symm
    subst hV
    rfl

end Sigma
