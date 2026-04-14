/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.Congruence.GeneralizedClosed
import LocaleLean.SigmaFrame.Quotient

/-!
# Sublocales of a σ-quotient: `S(C.Quotient) ≃o Iic C`

For `C : SigmaSublocale α`, the σ-sublocales of the quotient `C.Quotient`
correspond order-isomorphically to the σ-sublocales of `α` refining `C`
(those `A` with `A ≤ C` in our SigmaSublocale order = Manuell's `A ≥ C`).

## References

* Simpson, *Measure, Randomness, and Sublocales*, Prop 3.12.
* Manuell, *Congruence frames of frames and κ-frames*, Remark 2.29.
-/

universe u

namespace SigmaSublocale

variable {α : Type u} [SigmaFrame α]

/-! ### `comap`: pull back a σ-sublocale of `C.Quotient` along `mk` -/

/-- Pullback of `B : SigmaSublocale C.Quotient` to a σ-sublocale of `α`. -/
def comap (C : SigmaSublocale α) (B : SigmaSublocale C.Quotient) : SigmaSublocale α where
  rel x y := B.rel (Quotient.mk C x) (Quotient.mk C y)
  equiv :=
    { refl := fun _ => B.refl _
      symm := fun h => B.symm h
      trans := fun h₁ h₂ => B.trans h₁ h₂ }
  inf_congr := by
    intro a a' b b' ha hb
    change B.rel (Quotient.mk C (a ⊓ b)) (Quotient.mk C (a' ⊓ b'))
    rw [← Quotient.mk_inf, ← Quotient.mk_inf]
    exact B.inf_congr ha hb
  σSup_congr := by
    intro f g hfg
    change B.rel (Quotient.mk C (SigmaCompleteLattice.σSup f))
                 (Quotient.mk C (SigmaCompleteLattice.σSup g))
    rw [Quotient.mk_σSup, Quotient.mk_σSup]
    exact B.σSup_congr hfg

@[simp] theorem comap_rel (C : SigmaSublocale α) (B : SigmaSublocale C.Quotient)
    (x y : α) :
    (comap C B).rel x y ↔ B.rel (Quotient.mk C x) (Quotient.mk C y) := Iff.rfl

theorem comap_le (C : SigmaSublocale α) (B : SigmaSublocale C.Quotient) :
    comap C B ≤ C := by
  intro x y hC
  change B.rel (Quotient.mk C x) (Quotient.mk C y)
  rw [Quotient.mk_eq_mk.mpr hC]
  exact B.refl _

theorem comap_mono (C : SigmaSublocale α) {B₁ B₂ : SigmaSublocale C.Quotient}
    (h : B₁ ≤ B₂) : comap C B₁ ≤ comap C B₂ :=
  fun _ _ hrel => h _ _ hrel

/-! ### `pushforward`: descend `A ≤ C` to `C.Quotient` -/

private theorem descend_welldef {C A : SigmaSublocale α} (hAC : A ≤ C)
    {a b a' b' : α} (ha : a ≡ a' [σmod C]) (hb : b ≡ b' [σmod C]) :
    A.rel a b ↔ A.rel a' b' := by
  have ha' : A.rel a a' := hAC _ _ ha
  have hb' : A.rel b b' := hAC _ _ hb
  exact ⟨fun h => A.trans (A.trans (A.symm ha') h) hb',
         fun h => A.trans (A.trans ha' h) (A.symm hb')⟩

/-- Pushforward of `A ≤ C` to a σ-sublocale of `C.Quotient`.
Encoded concretely via `Quotient.liftOn₂` so that reflexivity/symmetry/transitivity
unfold neatly on `Quotient.mk`-inputs. -/
def pushforward {C A : SigmaSublocale α} (hAC : A ≤ C) :
    SigmaSublocale C.Quotient where
  rel q r := _root_.Quotient.liftOn₂ q r A.rel (fun _ _ _ _ ha hb =>
    propext (descend_welldef hAC ha hb))
  equiv :=
    { refl := fun q => by
        refine q.ind (fun x => ?_)
        exact A.refl x
      symm := fun {q r} h => by
        revert h
        refine q.ind (fun x => ?_)
        refine r.ind (fun y h => ?_)
        exact A.symm h
      trans := fun {q r s} h₁ h₂ => by
        revert h₁ h₂
        refine q.ind (fun x => r.ind (fun y => s.ind (fun z h₁ h₂ => ?_)))
        exact A.trans h₁ h₂ }
  inf_congr := by
    intro q q' r r' hq hr
    revert hq hr
    refine q.ind (fun a => q'.ind (fun a' => r.ind (fun b => r'.ind (fun b' hq hr => ?_))))
    change A.rel a a' at hq
    change A.rel b b' at hr
    change _root_.Quotient.liftOn₂ (Quotient.mk C a ⊓ Quotient.mk C b)
                                    (Quotient.mk C a' ⊓ Quotient.mk C b') A.rel _
    rw [Quotient.mk_inf, Quotient.mk_inf]
    exact A.inf_congr hq hr
  σSup_congr := by
    intro f g hfg
    -- Rewrite each `f i` as `mk C (f i).out`, similarly for g.
    have hf_eq : ∀ i, f i = Quotient.mk C (f i).out := fun i => (_root_.Quotient.out_eq _).symm
    have hg_eq : ∀ i, g i = Quotient.mk C (g i).out := fun i => (_root_.Quotient.out_eq _).symm
    have hfg' : ∀ i, A.rel (f i).out (g i).out := by
      intro i
      have h := hfg i
      rw [hf_eq i, hg_eq i] at h
      exact h
    -- Both sides of σSup_congr goal are on σSup f, σSup g; show A-relates their
    -- `out`-representative-σSup versions.
    have hfσ : (SigmaCompleteLattice.σSup f : C.Quotient) =
        Quotient.mk C (SigmaCompleteLattice.σSup (fun i => (f i).out)) := by
      rw [Quotient.mk_σSup]; congr 1; ext i; exact hf_eq i
    have hgσ : (SigmaCompleteLattice.σSup g : C.Quotient) =
        Quotient.mk C (SigmaCompleteLattice.σSup (fun i => (g i).out)) := by
      rw [Quotient.mk_σSup]; congr 1; ext i; exact hg_eq i
    rw [hfσ, hgσ]
    exact A.σSup_congr hfg'

@[simp] theorem pushforward_rel {C A : SigmaSublocale α} (hAC : A ≤ C) (x y : α) :
    (pushforward hAC).rel (Quotient.mk C x) (Quotient.mk C y) ↔ A.rel x y := Iff.rfl

/-! ### Inverse properties -/

theorem comap_pushforward {C A : SigmaSublocale α} (hAC : A ≤ C) :
    comap C (pushforward hAC) = A := by
  apply SigmaSublocale.ext
  intro x y
  exact pushforward_rel hAC x y

theorem pushforward_comap (C : SigmaSublocale α) (B : SigmaSublocale C.Quotient) :
    pushforward (comap_le C B) = B := by
  apply SigmaSublocale.ext
  intro q r
  refine q.ind (fun x => r.ind (fun y => ?_))
  exact Iff.rfl

theorem pushforward_mono {C A₁ A₂ : SigmaSublocale α}
    (h : A₁ ≤ A₂) (hAC₁ : A₁ ≤ C) (hAC₂ : A₂ ≤ C) :
    pushforward hAC₁ ≤ pushforward hAC₂ := by
  intro q r hqr
  revert hqr
  refine q.ind (fun x => r.ind (fun y hxy => ?_))
  change A₂.rel x y at hxy
  change A₁.rel x y
  exact h _ _ hxy

/-! ### Base case for Cor 2.30: `comap C (closedSub (mk a)) = C ⊓ closedSub a` -/

/-- Pullback of a closed sublocale of `C.Quotient`. This is the geometric core
for Cor 2.30: a closed sublocale of the quotient pulls back to `C` meet the
corresponding closed sublocale of `α`. -/
theorem comap_closedSub_mk (C : SigmaSublocale α) (a : α) :
    comap C (closedSub (Quotient.mk C a)) = C ⊓ closedSub a := by
  apply SigmaSublocale.ext
  intro x y
  -- LHS: B.rel (mk x) (mk y) with B = closedSub (mk a), unfolding to
  --   mk x ⊔ mk a = mk y ⊔ mk a, i.e., mk (x ⊔ a) = mk (y ⊔ a), i.e., C.rel (x ⊔ a) (y ⊔ a).
  change (closedSub (Quotient.mk C a)).rel (Quotient.mk C x) (Quotient.mk C y) ↔
         (C ⊓ closedSub a).rel x y
  change Quotient.mk C x ⊔ Quotient.mk C a = Quotient.mk C y ⊔ Quotient.mk C a ↔ _
  rw [Quotient.mk_sup, Quotient.mk_sup, Quotient.mk_eq_mk]
  -- C.rel (x ⊔ a) (y ⊔ a) ↔ (C ⊓ closedSub a).rel x y via Lemma 2.16 closed half.
  rw [show (C ⊓ closedSub a) = (closedSub a ⊓ C) from inf_comm _ _]
  exact (closedSub_inf_rel a C x y).symm

end SigmaSublocale
