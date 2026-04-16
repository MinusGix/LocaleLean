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

/-! ### `comap` preserves nonempty `sInf`

`comap C ⊤ = C ≠ ⊤` in general, so `comap` does not preserve `sInf` of the
empty set. It does preserve `sInf` of *nonempty* sets, matching the fact
that `comap` is the right adjoint of `pushforward` restricted to `Iic C`. -/

theorem comap_sInf_of_nonempty (C : SigmaSublocale α)
    {S : Set (SigmaSublocale C.Quotient)} (hS : S.Nonempty) :
    comap C (sInf S) = sInf ((comap C) '' S) := by
  apply le_antisymm
  · -- `comap C (sInf S) ≤ sInf (comap '' S)`: for each `comap C B` ∈ image,
    -- `comap C (sInf S) ≤ comap C B` by comap_mono + sInf_le.
    refine le_sInf ?_
    rintro _ ⟨B, hBS, rfl⟩
    exact comap_mono C (sInf_le hBS)
  · -- `sInf (comap '' S) ≤ comap C (sInf S)`: given `(comap C (sInf S)).rel x y`
    -- = `(sInf S).rel (mk x) (mk y)`, induct on `GeneratedRelSet` to lift back to α.
    intro x y hrel
    obtain ⟨B₀, hB₀⟩ := hS
    -- Motive: for any q r : C.Quotient in the GeneratedRelSet relation, for every
    -- pair (u, v) of α-representatives with q = mk u, r = mk v,
    -- (sInf (comap '' S)).rel u v.
    suffices h : ∀ q r : C.Quotient,
        (sInf S).rel q r →
          ∀ u v : α, q = Quotient.mk C u → r = Quotient.mk C v →
            (sInf (comap C '' S)).rel u v by
      exact h _ _ hrel x y rfl rfl
    intro q r hqr
    induction hqr with
    | @base rel hrel_mem u v hrel_uv =>
      obtain ⟨W, hW, rfl⟩ := Set.mem_setOf.mp hrel_mem
      intro u' v' hu hv
      -- `hrel_uv : W.rel u v`. After substitution `u = mk u', v = mk v'`:
      -- `W.rel (mk u') (mk v') = (comap C W).rel u' v'`.
      subst hu; subst hv
      refine sInf_le (Set.mem_image_of_mem _ hW) _ _ ?_
      exact hrel_uv
    | refl q =>
      intro u v hu hv
      -- q = mk u, q = mk v → mk u = mk v → C.rel u v.
      have hCuv : u ≡ v [σmod C] := Quotient.mk_eq_mk.mp (hu.symm.trans hv)
      have hle : sInf (comap C '' S) ≤ C :=
        le_trans (sInf_le (Set.mem_image_of_mem _ hB₀)) (comap_le C B₀)
      exact hle _ _ hCuv
    | symm _ ih =>
      intro u v hu hv
      exact (sInf (comap C '' S)).symm (ih v u hv hu)
    | @trans q r s _ _ ih₁ ih₂ =>
      intro u v hu hv
      -- Need an α-representative of r. Pick `r.out`.
      have hr : r = Quotient.mk C r.out := (_root_.Quotient.out_eq r).symm
      exact (sInf (comap C '' S)).trans (ih₁ u r.out hu hr) (ih₂ r.out v hr hv)
    | @inf_congr a a' b b' _ _ ih₁ ih₂ =>
      intro u v hu hv
      have ha : a = Quotient.mk C a.out := (_root_.Quotient.out_eq a).symm
      have ha' : a' = Quotient.mk C a'.out := (_root_.Quotient.out_eq a').symm
      have hb : b = Quotient.mk C b.out := (_root_.Quotient.out_eq b).symm
      have hb' : b' = Quotient.mk C b'.out := (_root_.Quotient.out_eq b').symm
      have hCu : Quotient.mk C u = Quotient.mk C (a.out ⊓ b.out) := by
        rw [← Quotient.mk_inf, ← ha, ← hb, hu]
      have hCv : Quotient.mk C v = Quotient.mk C (a'.out ⊓ b'.out) := by
        rw [← Quotient.mk_inf, ← ha', ← hb', hv]
      have hCu' : u ≡ a.out ⊓ b.out [σmod C] := Quotient.mk_eq_mk.mp hCu
      have hCv' : v ≡ a'.out ⊓ b'.out [σmod C] := Quotient.mk_eq_mk.mp hCv
      have hle : sInf (comap C '' S) ≤ C :=
        le_trans (sInf_le (Set.mem_image_of_mem _ hB₀)) (comap_le C B₀)
      have hsinf_ab : (sInf (comap C '' S)).rel (a.out ⊓ b.out) (a'.out ⊓ b'.out) :=
        (sInf (comap C '' S)).inf_congr (ih₁ a.out a'.out ha ha')
                                         (ih₂ b.out b'.out hb hb')
      -- u ~sInf a.out ⊓ b.out ~sInf a'.out ⊓ b'.out ~sInf v.
      exact (sInf (comap C '' S)).trans
        ((sInf (comap C '' S)).trans (hle _ _ hCu') hsinf_ab)
        (hle _ _ (C.symm hCv'))
    | @σSup_congr f g _ ih =>
      intro u v hu hv
      -- f, g : ℕ → C.Quotient; u, v satisfy mk u = σSup f, mk v = σSup g.
      -- Pick α-reps (f i).out, (g i).out.
      have hf : ∀ i, f i = Quotient.mk C (f i).out := fun i => (_root_.Quotient.out_eq _).symm
      have hg : ∀ i, g i = Quotient.mk C (g i).out := fun i => (_root_.Quotient.out_eq _).symm
      -- u ~_C σSup (f i).out, v ~_C σSup (g i).out.
      have hCu : Quotient.mk C u =
          Quotient.mk C (SigmaCompleteLattice.σSup (fun i => (f i).out)) := by
        rw [← hu, Quotient.mk_σSup]; congr 1; ext i; exact hf i
      have hCv : Quotient.mk C v =
          Quotient.mk C (SigmaCompleteLattice.σSup (fun i => (g i).out)) := by
        rw [← hv, Quotient.mk_σSup]; congr 1; ext i; exact hg i
      have hCu' := Quotient.mk_eq_mk.mp hCu
      have hCv' := Quotient.mk_eq_mk.mp hCv
      have hle : sInf (comap C '' S) ≤ C :=
        le_trans (sInf_le (Set.mem_image_of_mem _ hB₀)) (comap_le C B₀)
      have hsinf_σ : (sInf (comap C '' S)).rel
          (SigmaCompleteLattice.σSup (fun i => (f i).out))
          (SigmaCompleteLattice.σSup (fun i => (g i).out)) :=
        (sInf (comap C '' S)).σSup_congr (fun i => ih i (f i).out (g i).out (hf i) (hg i))
      exact (sInf (comap C '' S)).trans
        ((sInf (comap C '' S)).trans (hle _ _ hCu') hsinf_σ)
        (hle _ _ (C.symm hCv'))

/-! ### Base case for Cor 2.30: `comap C (closedSub (mk a)) = C ⊓ closedSub a` -/

/-- Pullback of a closed sublocale of `C.Quotient`. Base case for Cor 2.30. -/
theorem comap_closedSub_mk (C : SigmaSublocale α) (a : α) :
    comap C (closedSub (Quotient.mk C a)) = C ⊓ closedSub a := by
  apply SigmaSublocale.ext
  intro x y
  change (closedSub (Quotient.mk C a)).rel (Quotient.mk C x) (Quotient.mk C y) ↔
         (C ⊓ closedSub a).rel x y
  change Quotient.mk C x ⊔ Quotient.mk C a = Quotient.mk C y ⊔ Quotient.mk C a ↔ _
  rw [Quotient.mk_sup, Quotient.mk_sup, Quotient.mk_eq_mk]
  rw [show (C ⊓ closedSub a) = (closedSub a ⊓ C) from inf_comm _ _]
  exact (closedSub_inf_rel a C x y).symm

/-! ### `comap` is order-reflecting -/

/-- `comap` is an order-embedding (order-reflecting): `comap C B ≤ comap C B' ↔ B ≤ B'`. -/
theorem comap_le_comap_iff (C : SigmaSublocale α) (B B' : SigmaSublocale C.Quotient) :
    comap C B ≤ comap C B' ↔ B ≤ B' := by
  refine ⟨fun h => ?_, fun h => comap_mono C h⟩
  -- Reflect via pushforward ∘ comap = id.
  have h₁ := pushforward_comap C B
  have h₂ := pushforward_comap C B'
  have h' := pushforward_mono h (comap_le C B) (comap_le C B')
  rw [h₁, h₂] at h'
  exact h'

/-! ### σ-ideal correspondence: `mk a ∈ gCS (pushforward hAC) ↔ a ∈ gCS A`

For `A ≤ C`, an element `a : α` witnesses generalised-closedness of `A` iff
its image `mk C a` witnesses generalised-closedness of `pushforward hAC` on the
quotient side. This is the key step toward Cor 2.30. -/

private theorem principal_le_iff_α {I : SigmaIdeal α} {b : α} :
    SigmaIdeal.principal b ≤ I ↔ b ∈ I :=
  ⟨fun h => h (SigmaIdeal.self_mem_principal b), fun hb _ hab =>
    I.down_closed (SigmaIdeal.mem_principal.mp hab) hb⟩

private theorem principal_le_iff_Q {C : SigmaSublocale α} {I : SigmaIdeal C.Quotient}
    {b : C.Quotient} :
    SigmaIdeal.principal b ≤ I ↔ b ∈ I :=
  ⟨fun h => h (SigmaIdeal.self_mem_principal b), fun hb _ hab =>
    I.down_closed (SigmaIdeal.mem_principal.mp hab) hb⟩

private theorem mem_gCS_iff_le_closedSub_α
    (X : SigmaSublocale α) (b : α) :
    b ∈ generalizedClosedStar X ↔ X ≤ closedSub b := by
  rw [← principal_le_iff_α, generalizedClosedStar_galois, generalizedClosed_principal]

private theorem mem_gCS_iff_le_closedSub_Q
    (C : SigmaSublocale α) (X : SigmaSublocale C.Quotient) (b : C.Quotient) :
    b ∈ generalizedClosedStar X ↔ X ≤ closedSub b := by
  rw [← principal_le_iff_Q, generalizedClosedStar_galois, generalizedClosed_principal]

theorem mk_mem_generalizedClosedStar_pushforward_iff
    {C A : SigmaSublocale α} (hAC : A ≤ C) (a : α) :
    Quotient.mk C a ∈ generalizedClosedStar (pushforward hAC) ↔
      a ∈ generalizedClosedStar A := by
  rw [mem_gCS_iff_le_closedSub_Q, mem_gCS_iff_le_closedSub_α]
  -- `pushforward hAC ≤ closedSub (mk a) ↔ A ≤ closedSub a` via comap iso + A ≤ C.
  rw [← comap_le_comap_iff C (pushforward hAC) (closedSub (Quotient.mk C a)),
      comap_pushforward, comap_closedSub_mk]
  exact ⟨fun h => le_trans h inf_le_right, fun h => le_inf hAC h⟩

/-! ### Manuell Cor 2.30 -/

/-- **Manuell Corollary 2.30.** For `A ≤ C : SigmaSublocale α`, the closure of
`A` computed in the quotient `SigmaSublocale C.Quotient` pulls back to
`C ⊓ genClosure A` in `SigmaSublocale α`. -/
theorem comap_genClosure_pushforward {C A : SigmaSublocale α} (hAC : A ≤ C) :
    comap C (genClosure (pushforward hAC)) = C ⊓ genClosure A := by
  apply le_antisymm
  · -- ≤: `comap C (gC ph) ≤ C ⊓ genClosure A` via `le_inf (comap_le _) (le_sInf …)`.
    refine le_inf (comap_le C _) ?_
    -- Show `comap C (gC ph) ≤ genClosure A = sInf {closedSub a | a ∈ gCS A}`.
    unfold genClosure generalizedClosed
    refine le_sInf ?_
    rintro _ ⟨a, ha, rfl⟩
    -- a ∈ gCS A ⇒ mk a ∈ gCS (ph) (by the correspondence) ⇒ gC ph ≤ closedSub (mk a).
    have hmk : Quotient.mk C a ∈ generalizedClosedStar (pushforward hAC) :=
      (mk_mem_generalizedClosedStar_pushforward_iff hAC a).mpr ha
    have hclosedQ : genClosure (pushforward hAC) ≤ closedSub (Quotient.mk C a) :=
      generalizedClosed_le_closedSub hmk
    -- Pull back via `comap`: `comap C (gC ph) ≤ comap C (closedSub (mk a)) = C ⊓ closedSub a`.
    have := comap_mono C hclosedQ
    rw [comap_closedSub_mk] at this
    exact le_trans this inf_le_right
  · -- ≥: use the iso. `pushforward (C ⊓ gCA ≤ C) ≤ gC ph` via le_sInf.
    rw [← comap_pushforward (C := C) (inf_le_left : C ⊓ genClosure A ≤ C)]
    refine comap_mono C ?_
    unfold genClosure generalizedClosed
    refine le_sInf ?_
    rintro _ ⟨q, hq, rfl⟩
    -- q ∈ gCS (ph). Pick a = q.out, so q = mk C a. Then a ∈ gCS A (correspondence).
    -- Then A ≤ closedSub a, so C ⊓ genClosure A ≤ closedSub a.
    -- Push forward: pushforward ≤ closedSub (mk a) = closedSub q.
    have hq' : q = Quotient.mk C q.out := (_root_.Quotient.out_eq q).symm
    have hmk : Quotient.mk C q.out ∈ generalizedClosedStar (pushforward hAC) := hq' ▸ hq
    have ha : q.out ∈ generalizedClosedStar A :=
      (mk_mem_generalizedClosedStar_pushforward_iff hAC q.out).mp hmk
    -- genClosure A ≤ closedSub q.out, so C ⊓ genClosure A ≤ closedSub q.out.
    have hclosed : C ⊓ genClosure A ≤ closedSub q.out :=
      le_trans inf_le_right (generalizedClosed_le_closedSub ha)
    -- Goal: pushforward (inf_le_left) ≤ closedSub q. Use comap order-reflecting.
    rw [hq']
    rw [← comap_le_comap_iff C (pushforward _) (closedSub (Quotient.mk C q.out))]
    rw [comap_pushforward, comap_closedSub_mk]
    exact le_inf inf_le_left hclosed

/-! ### Bundled order-iso: `S(C.Quotient) ≃o Iic C`

The `comap`/`pushforward` pair assembled as a bundled `OrderIso` between
`SigmaSublocale C.Quotient` and `{B : SigmaSublocale α // B ≤ C}`. Directly
encodes Manuell Prop 2.55(c) — "congruences of the quotient `L/C` correspond
to congruences of `L` that refine `C`." -/

/-- The bundled order iso `SigmaSublocale C.Quotient ≃o Iic C` sending
`B ↦ ⟨comap C B, comap_le C B⟩`, inverse `⟨A, hAC⟩ ↦ pushforward hAC`. -/
def comapOrderIso (C : SigmaSublocale α) :
    SigmaSublocale C.Quotient ≃o Set.Iic C where
  toFun B := ⟨comap C B, comap_le C B⟩
  invFun A := pushforward A.2
  left_inv B := pushforward_comap C B
  right_inv A := Subtype.ext (comap_pushforward A.2)
  map_rel_iff' := comap_le_comap_iff C _ _

end SigmaSublocale
