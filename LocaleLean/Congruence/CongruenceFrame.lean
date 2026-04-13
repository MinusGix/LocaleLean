/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.SigmaFrame.Free
import LocaleLean.SigmaFrame.Quotient
import LocaleLean.SigmaSublocale.Generated

/-!
# The congruence σ-frame `𝔠L` (Manuell Def 2.46, Cor 2.52)

Following Manuell, *Congruence frames of frames and κ-frames* §2.7, we define
`CongruenceFrame α` — the σ-frame presented by generators `∇_a, Δ_a` (one pair
per `a : α`) subject to the relations of Def 2.46:

* `a ↦ ∇_a` is a σ-frame homomorphism `α →σ CongruenceFrame α`;
* `∇_a ⊓ Δ_a = ⊥` and `∇_a ⊔ Δ_a = ⊤` for all `a : α`.

The universal property `lift` extends any σ-frame hom `φ : α →σ M` paired with a
pointwise complement `ψ : α → M` (i.e. `φ a ⊓ ψ a = ⊥`, `φ a ⊔ ψ a = ⊤`) to a
unique σ-frame hom `CongruenceFrame α →σ M`.

The `Presented` infrastructure (`LocaleLean/SigmaFrame/Presented.lean`) only
supports relations between *generators*. Our Def 2.46 relations involve σ-frame
operations on both sides, so we build the quotient directly via `Generated` +
`Quotient` rather than through `Presented`.

## Bridge to `SigmaSublocale α` (Theorem 2.51)

Thm 2.51 identifies 𝔠L with the lattice of generalised-closed congruences on
`SigmaSublocale α`. A direct σ-frame hom `CongruenceFrame α →σ SigmaSublocale α`
would send `∇_a ↦ closedSub a`, `Δ_a ↦ openSub a` — but `SigmaSublocale α` is
only a coframe, not a σ-frame: the required σ-join distributivity is the *frame*
law, which fails. The natural target is `(SigmaSublocale α)ᵒᵈ`, whose σ-frame
structure dualizes the coframe law (pending a dedicated instance). With that
instance, `lift nablaSub openSub _ _` — using the existing complementarity
`closedSub_inf_openSub` / `closedSub_sup_openSub_eq_top` — yields the Thm 2.51
bridge. TODO.

## References

* Manuell, *Congruence frames of frames and κ-frames*, Def 2.46, Thm 2.51,
  Cor 2.52. (`docs/manuell_congruence_frames.pdf`.)
-/

universe u v

namespace CongruenceFrame

/-- Tag for the two families of generators: `Sum.inl a ↦ ∇_a`, `Sum.inr a ↦ Δ_a`. -/
abbrev Gen (α : Type u) : Type u := α ⊕ α

variable {α : Type u} [SigmaFrame α] [DecidableEq α]

/-- The `∇_a` generator inside the free σ-frame. -/
def nablaGen (a : α) : FreeσFrame (Gen α) := FreeσFrame.unit (Sum.inl a)

/-- The `Δ_a` generator inside the free σ-frame. -/
def deltaGen (a : α) : FreeσFrame (Gen α) := FreeσFrame.unit (Sum.inr a)

/-- Def 2.46 relations on `FreeσFrame (Gen α)`:

* `nabla_top`, `nabla_bot`, `nabla_inf`, `nabla_σSup` ensure that `∇` is a
  σ-frame homomorphism (`map_sup` is derived from `map_σSup`).
* `complement_inf`, `complement_sup` give the complementary-pair law.
-/
inductive Rel : FreeσFrame (Gen α) → FreeσFrame (Gen α) → Prop
  | nabla_top  : Rel (nablaGen (⊤ : α)) ⊤
  | nabla_bot  : Rel (nablaGen (⊥ : α)) ⊥
  | nabla_inf (a b : α) : Rel (nablaGen (a ⊓ b)) (nablaGen a ⊓ nablaGen b)
  | nabla_σSup (f : ℕ → α) :
      Rel (nablaGen (SigmaCompleteLattice.σSup f))
          (SigmaCompleteLattice.σSup (fun n => nablaGen (f n)))
  | complement_inf (a : α) : Rel (nablaGen a ⊓ deltaGen a) ⊥
  | complement_sup (a : α) : Rel (nablaGen a ⊔ deltaGen a) ⊤

end CongruenceFrame

/-- The congruence σ-frame `𝔠L` of a σ-frame `L` (Manuell Def 2.46). -/
def CongruenceFrame (α : Type u) [SigmaFrame α] [DecidableEq α] : Type u :=
  (SigmaSublocale.generated (@CongruenceFrame.Rel α _ _)).Quotient

namespace CongruenceFrame

variable {α : Type u} [SigmaFrame α] [DecidableEq α]

noncomputable instance : SigmaFrame (CongruenceFrame α) :=
  inferInstanceAs
    (SigmaFrame (SigmaSublocale.generated (@CongruenceFrame.Rel α _ _)).Quotient)

/-- Shorthand for the quotient σ-congruence underlying `𝔠L`. -/
abbrev cong (α : Type u) [SigmaFrame α] [DecidableEq α] :
    SigmaSublocale (FreeσFrame (Gen α)) :=
  SigmaSublocale.generated (@CongruenceFrame.Rel α _ _)

/-- The quotient map `FreeσFrame (Gen α) →σ CongruenceFrame α`. -/
noncomputable def ofFree : FreeσFrame (Gen α) →σ CongruenceFrame α :=
  SigmaSublocale.Quotient.mkHom (cong α)

/-- The closed-congruence generator `∇_a ∈ 𝔠L`. -/
noncomputable def nabla (a : α) : CongruenceFrame α := ofFree (nablaGen a)

/-- The open-congruence generator `Δ_a ∈ 𝔠L`. -/
noncomputable def delta (a : α) : CongruenceFrame α := ofFree (deltaGen a)

/-! ### Def 2.46 relations descended to `𝔠L` -/

private theorem rel_eq {x y : FreeσFrame (Gen α)} (h : Rel x y) :
    ofFree x = ofFree y :=
  SigmaSublocale.Quotient.mk_eq_mk.mpr (SigmaSublocale.rel_generated h)

@[simp] theorem nabla_top : nabla (⊤ : α) = ⊤ := by
  have h := rel_eq (@Rel.nabla_top α _ _)
  rw [ofFree.map_top] at h
  exact h

@[simp] theorem nabla_bot : nabla (⊥ : α) = ⊥ := by
  have h := rel_eq (@Rel.nabla_bot α _ _)
  rw [ofFree.map_bot] at h
  exact h

@[simp] theorem nabla_inf (a b : α) : nabla (a ⊓ b) = nabla a ⊓ nabla b := by
  have h := rel_eq (Rel.nabla_inf a b)
  rw [ofFree.map_inf] at h
  exact h

@[simp] theorem nabla_σSup (f : ℕ → α) :
    nabla (SigmaCompleteLattice.σSup f) =
      SigmaCompleteLattice.σSup (fun n => nabla (f n)) := by
  have h := rel_eq (Rel.nabla_σSup f)
  rw [ofFree.map_σSup] at h
  exact h

@[simp] theorem nabla_inf_delta (a : α) : nabla a ⊓ delta a = ⊥ := by
  have h := rel_eq (Rel.complement_inf a)
  rw [ofFree.map_inf, ofFree.map_bot] at h
  exact h

@[simp] theorem nabla_sup_delta (a : α) : nabla a ⊔ delta a = ⊤ := by
  have h := rel_eq (Rel.complement_sup a)
  rw [ofFree.map_sup, ofFree.map_top] at h
  exact h

/-- `∇_a` and `Δ_a` are complements in `𝔠L`. -/
theorem isCompl_nabla_delta (a : α) : IsCompl (nabla a) (delta a) :=
  ⟨disjoint_iff.mpr (nabla_inf_delta a), codisjoint_iff.mpr (nabla_sup_delta a)⟩

/-! ### `∇` as a σ-frame homomorphism -/

/-- The closed-congruence embedding `∇ : α →σ 𝔠L`. -/
noncomputable def nablaHom : α →σ CongruenceFrame α where
  toFun := nabla
  map_inf' := nabla_inf
  map_top' := nabla_top
  map_bot' := nabla_bot
  map_σSup' := nabla_σSup

@[simp] theorem nablaHom_apply (a : α) : nablaHom a = nabla (α := α) a := rfl

/-- `∇` preserves binary `⊔` (derived as a consequence of `nablaHom` being a σ-frame hom). -/
@[simp] theorem nabla_sup (a b : α) : nabla (a ⊔ b) = nabla a ⊔ nabla b :=
  nablaHom.map_sup a b

/-! ### Basic lemmas about `Δ` (from the complementary-pair law) -/

/-- `Δ_⊥ = ⊤` (complement of `∇_⊥ = ⊥`). -/
@[simp] theorem delta_bot : delta (⊥ : α) = ⊤ := by
  have h := nabla_sup_delta (⊥ : α)
  rwa [nabla_bot, bot_sup_eq] at h

/-- `Δ_⊤ = ⊥` (complement of `∇_⊤ = ⊤`). -/
@[simp] theorem delta_top : delta (⊤ : α) = ⊥ := by
  have h := nabla_inf_delta (⊤ : α)
  rwa [nabla_top, top_inf_eq] at h

/-! ### Universal property

Given a σ-frame hom `φ : α →σ M` and a function `ψ : α → M` pointwise
complementary to `φ`, there is a unique σ-frame hom `CongruenceFrame α →σ M`
extending `∇ ↦ φ` and `Δ ↦ ψ`. -/

namespace Universal

variable {M : Type v} [SigmaFrame M]

/-- The function on generators: `∇_a ↦ φ a`, `Δ_a ↦ ψ a`. -/
def genFun (φ : α →σ M) (ψ : α → M) : Gen α → M
  | Sum.inl a => φ a
  | Sum.inr a => ψ a

theorem liftFree_respects (φ : α →σ M) (ψ : α → M)
    (hinf : ∀ a, φ a ⊓ ψ a = ⊥) (hsup : ∀ a, φ a ⊔ ψ a = ⊤) :
    ∀ {x y : FreeσFrame (Gen α)}, Rel x y →
      FreeσFrame.lift (genFun φ ψ) x = FreeσFrame.lift (genFun φ ψ) y := by
  set F : FreeσFrame (Gen α) →σ M := FreeσFrame.lift (genFun φ ψ) with hF
  have hnabla : ∀ a : α, F (nablaGen a) = φ a := by
    intro a
    change F (FreeσFrame.unit (Sum.inl a)) = φ a
    rw [hF, FreeσFrame.lift_unit]; rfl
  have hdelta : ∀ a : α, F (deltaGen a) = ψ a := by
    intro a
    change F (FreeσFrame.unit (Sum.inr a)) = ψ a
    rw [hF, FreeσFrame.lift_unit]; rfl
  intro x y h
  cases h with
  | nabla_top =>
    rw [hnabla, φ.map_top, F.map_top]
  | nabla_bot =>
    rw [hnabla, φ.map_bot, F.map_bot]
  | nabla_inf a b =>
    rw [hnabla, φ.map_inf, F.map_inf, hnabla, hnabla]
  | nabla_σSup f =>
    rw [hnabla, φ.map_σSup, F.map_σSup]
    congr 1; ext n; exact (hnabla (f n)).symm
  | complement_inf a =>
    rw [F.map_inf, hnabla, hdelta, hinf, F.map_bot]
  | complement_sup a =>
    rw [F.map_sup, hnabla, hdelta, hsup, F.map_top]

end Universal

/-- Unique σ-frame hom `CongruenceFrame α →σ M` induced by a complemented pair
`(φ, ψ)`. -/
noncomputable def lift {M : Type v} [SigmaFrame M]
    (φ : α →σ M) (ψ : α → M)
    (hinf : ∀ a, φ a ⊓ ψ a = ⊥) (hsup : ∀ a, φ a ⊔ ψ a = ⊤) :
    CongruenceFrame α →σ M :=
  SigmaSublocale.Quotient.descend (FreeσFrame.lift (Universal.genFun φ ψ)) fun h => by
    have hle :
        SigmaSublocale.kernel (FreeσFrame.lift (Universal.genFun φ ψ)) ≤ cong α :=
      SigmaSublocale.le_generated
        (fun _ _ hR => Universal.liftFree_respects φ ψ hinf hsup hR)
    exact hle _ _ h

@[simp] theorem lift_nabla {M : Type v} [SigmaFrame M]
    (φ : α →σ M) (ψ : α → M)
    (hinf : ∀ a, φ a ⊓ ψ a = ⊥) (hsup : ∀ a, φ a ⊔ ψ a = ⊤) (a : α) :
    lift φ ψ hinf hsup (nabla a) = φ a := by
  change FreeσFrame.lift (Universal.genFun φ ψ) (FreeσFrame.unit (Sum.inl a)) = φ a
  rw [FreeσFrame.lift_unit]; rfl

@[simp] theorem lift_delta {M : Type v} [SigmaFrame M]
    (φ : α →σ M) (ψ : α → M)
    (hinf : ∀ a, φ a ⊓ ψ a = ⊥) (hsup : ∀ a, φ a ⊔ ψ a = ⊤) (a : α) :
    lift φ ψ hinf hsup (delta a) = ψ a := by
  change FreeσFrame.lift (Universal.genFun φ ψ) (FreeσFrame.unit (Sum.inr a)) = ψ a
  rw [FreeσFrame.lift_unit]; rfl

/-- Uniqueness: any σ-frame hom out of `𝔠L` matching `∇ ↦ φ` and `Δ ↦ ψ`
on generators equals `lift`. -/
theorem lift_unique {M : Type v} [SigmaFrame M]
    (φ : α →σ M) (ψ : α → M)
    (hinf : ∀ a, φ a ⊓ ψ a = ⊥) (hsup : ∀ a, φ a ⊔ ψ a = ⊤)
    (g : CongruenceFrame α →σ M)
    (hnabla : ∀ a, g (nabla a) = φ a) (hdelta : ∀ a, g (delta a) = ψ a) :
    g = lift φ ψ hinf hsup := by
  have hcomp :
      (g.comp (SigmaSublocale.Quotient.mkHom (cong α)) : FreeσFrame (Gen α) →σ M) =
        FreeσFrame.lift (Universal.genFun φ ψ) := by
    apply FreeσFrame.lift_unique
    intro gen
    cases gen with
    | inl a =>
      change g (ofFree (FreeσFrame.unit (Sum.inl a))) = Universal.genFun φ ψ (Sum.inl a)
      exact hnabla a
    | inr a =>
      change g (ofFree (FreeσFrame.unit (Sum.inr a))) = Universal.genFun φ ψ (Sum.inr a)
      exact hdelta a
  ext q
  refine q.ind (fun x => ?_)
  change g (ofFree x) = FreeσFrame.lift (Universal.genFun φ ψ) x
  exact DFunLike.congr_fun hcomp x

end CongruenceFrame
