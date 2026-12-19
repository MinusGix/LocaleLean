/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ConditioningHull
import LocaleLean.Integration.Representative
import LocaleLean.Integration.L1Space

/-! # Continuous versions under measured refinement

A version realizes the transported signed class on every refined open.
Agreement on old tests alone would allow adding fresh mean-zero noise.
-/

open scoped LocaleIntegral ENNReal
namespace LocaleLean.Integration.Conditioning
open SigmaValuation Reals
open SigmaSublocale (IsFitted)
noncomputable section
universe u
variable {X Y Z : Type u} [SigmaFrame X] [SigmaFrame Y] [SigmaFrame Z]
  {μ : SigmaValuation X} {ν : SigmaValuation Y} {ρ : SigmaValuation Z}
  (h : X →σ Y) (hm : ∀ U, ν (h U) = μ U)

def Version (s : L¹ₗ μ) (F : C Y) : Prop :=
  ∃ p : IntegrablePair μ, SignedLayer.mk p = s ∧
    (SignedLayer.mk (p.pullback h hm)).Represents F

variable {h hm} {s : L¹ₗ μ} {F : C Y}

theorem Version.integralOn (r : Version h hm s F) (g : LayerIntegrable ν F) (U : X) :
    g.parts.integralOn (h U) = s.integralOn U := by
  obtain ⟨p, rfl, a, e⟩ := r
  exact (congrFun ((SignedLayer.mk_eq_iff _ _).mp e) (h U)).trans (p.integralOn_pullback h hm U)

/-- A law-preserving map into a faithful target respects equality of
signed classes, independently of any choice of a continuous version. -/
theorem pullback_mk_eq [IsFiniteValuation μ] (fit : IsFitted X) (hν : Random.IsFaithful ν)
    (h : X →σ Y) (hm : ∀ U, ν (h U) = μ U) {p q : IntegrablePair μ}
    (hp : SignedLayer.mk p = SignedLayer.mk q) :
    SignedLayer.mk (p.pullback h hm) = SignedLayer.mk (q.pullback h hm) := by
  apply (SignedLayer.mk_eq_iff _ _).mpr
  apply (IntegrablePair.integralOn_eq_iff _ _).mpr
  apply congrArg (fun k => k •ₗ ν)
  change p.pos.pullback h + q.neg.pullback h = q.pos.pullback h + p.neg.pullback h
  rw [← LowerFunction.pullback_add, ← LowerFunction.pullback_add]
  ext t
  have eq := congrArg (fun k : 𝓛₊ _ => k.above t)
    ((SignedLayer.mk_eq_iff_random fit p q).mp hp)
  obtain ⟨a, b⟩ := (Random.ran_rel_iff μ fit ((p.pos + q.neg).above t)
    ((q.pos + p.neg).above t)).mp (SigmaSublocale.Quotient.mk_eq_mk.mp eq)
  have aux (U V : X) (ha : μ U = μ (U ⊓ V)) (hb : μ V = μ (U ⊓ V)) : h U = h V := by
    exact (hν (h (U ⊓ V)) (h U) (h.monotone inf_le_left) (by rw [hm, hm, ha])).symm.trans
      (hν _ (h V) (h.monotone inf_le_right) (by rw [hm, hm, hb]))
  exact aux _ _ a b

theorem Version.represents [IsFiniteValuation μ] (fit : IsFitted X)
    (hν : Random.IsFaithful ν) (r : Version h hm s F)
    (p : IntegrablePair μ) (hp : SignedLayer.mk p = s) :
    (SignedLayer.mk (p.pullback h hm)).Represents F := by
  obtain ⟨q, rfl, rq⟩ := r
  rw [pullback_mk_eq fit hν h hm hp]
  exact rq

theorem Version.unique [IsFiniteValuation μ] [IsFiniteValuation ν] (fit : IsFitted X)
    (hν : Random.IsFaithful ν) {G : C Y} (r : Version h hm s F) (t : Version h hm s G) :
    F = G := by
  obtain ⟨p, hp, rp⟩ := r
  exact rp.unique (t.represents fit hν p hp) hν

variable (k : Y →σ Z) (km : ∀ V, ρ (k V) = ν V)

include km in
theorem integrable_iff (F : C Y) : LayerIntegrable ρ (C.pullback k F) ↔ LayerIntegrable ν F := by
  have e : (NonnegFunction.abs (C.pullback k F)).toLower =
      (NonnegFunction.abs F).toLower.pullback k := by
    ext q
    rw [NonnegFunction.toLower_above, NonnegFunction.toC_abs, ← C.abs_pullback, C.pullback_apply]
    rfl
  rw [LayerIntegrable, e, layerIntegral_pullback ν ρ k km, LayerIntegrable]

theorem parts_pullback (a : LayerIntegrable ν F) (b : LayerIntegrable ρ (C.pullback k F)) :
    b.parts = a.parts.pullback k km := by
  apply IntegrablePair.ext
  · ext q
    change C.posPart (C.pullback k F) (upperRay q) = k (C.posPart F (upperRay q))
    rw [← C.posPart_pullback, C.pullback_apply]
  · ext q
    change C.negPart (C.pullback k F) (upperRay q) = k (C.negPart F (upperRay q))
    rw [← C.negPart_pullback, C.pullback_apply]

variable (l : X →σ Z) (lm : ∀ U, ρ (l U) = μ U) (e : ∀ U, k (h U) = l U)

include e in
theorem pair_triangle (p : IntegrablePair μ) :
    (p.pullback h hm).pullback k km = p.pullback l lm := by
  apply IntegrablePair.ext <;> ext q <;> exact e _

include e km in
theorem Version.lift [IsFiniteValuation ν] (hν : Random.IsFaithful ν)
    (r : Version h hm s F) : Version l lm s (C.pullback k F) := by
  obtain ⟨p, hp, a, ha⟩ := r
  have b := (integrable_iff k km F).mpr a
  refine ⟨p, hp, b, ?_⟩
  rw [parts_pullback k km a b, ← pair_triangle (hm := hm) k km l lm e p, SignedLayer.mk_eq_iff,
    IntegrablePair.integralOn_eq_iff]
  apply congrArg (fun g => g •ₗ ρ)
  have eq := (IntegrablePair.integralOn_eq_iff_faithful _ _ hν).mp
    ((SignedLayer.mk_eq_iff _ _).mp ha)
  simpa only [LowerFunction.pullback_add, IntegrablePair.pullback] using
    congrArg (LowerFunction.pullback k) eq

include e km in
theorem Version.reflect (r : Version l lm s (C.pullback k F)) : Version h hm s F := by
  obtain ⟨p, hp, b, hb⟩ := r
  have a := (integrable_iff k km F).mp b
  refine ⟨p, hp, a, ?_⟩
  rw [parts_pullback k km a b, ← pair_triangle (hm := hm) k km l lm e p] at hb
  apply SignedLayer.ext
  intro V
  exact (a.parts.integralOn_pullback k km V).symm.trans
    ((congrFun ((SignedLayer.mk_eq_iff _ _).mp hb) (k V)).trans
      ((p.pullback h hm).integralOn_pullback k km V))

section
variable (h : X →σ Y) (hm : ∀ U, ν (h U) = μ U)
  (hc : ∀ U, ∃ V, IsCompl (h U) V)

include hc in
theorem separated_of_complements (f : 𝓛₊ X) : (f.pullback h).SeparatedCuts := by
  intro p q hpq
  obtain ⟨V, c⟩ := hc (f.above q)
  exact ⟨V, c.inf_eq_bot, top_unique (c.sup_eq_top.ge.trans
    (sup_le_sup_right (h.monotone (f.antitone hpq.le)) V))⟩

include hc in
/-- Deciding the original opens already realizes every old signed class. -/
theorem exists_of_complements [IsFiniteValuation ν] (hν : Random.IsFaithful ν) (s : L¹ₗ μ) :
    ∃ G, Version h hm s G := by
  induction s using Quotient.inductionOn with
  | _ p =>
    obtain ⟨G, r⟩ := (p.pullback h hm).exists_rep_of_separated hν
      (separated_of_complements h hc p.pos) (separated_of_complements h hc p.neg)
    exact ⟨G, p, rfl, r⟩

end

variable [IsFiniteValuation μ] (fit : IsFitted X)

theorem separated (f : 𝓛₊ X) : (f.pullback (embed μ fit)).SeparatedCuts :=
  separated_of_complements _ (complemented μ fit) f

theorem exists_price (s : L¹ₗ μ) : ∃ G, Version (embed μ fit) (mass_embed μ fit) s G :=
  exists_of_complements _ _ (complemented μ fit) (faithful μ fit) s

def price (s : L¹ₗ μ) := (exists_price fit s).choose

theorem price_spec (s : L¹ₗ μ) :
    Version (embed μ fit) (mass_embed μ fit) s (price fit s) :=
  (exists_price fit s).choose_spec

theorem comparison [IsFiniteValuation ν] (fy : IsFitted Y)
    (hν : Random.IsFaithful ν) (r : Version h hm s F) :
    C.pullback (extend fit fy h hm) (price fit s) = C.pullback (embed ν fy) F := by
  let lm := fun U => (mass_embed ν fy (h U)).trans (hm U)
  exact Version.unique fit (faithful ν fy)
    ((price_spec fit s).lift _ (extend_mass fit fy h hm) ((embed ν fy).comp h) lm
      (extend_embed fit fy h hm) (faithful μ fit))
    (r.lift _ (mass_embed ν fy) ((embed ν fy).comp h) lm (fun _ => rfl) hν)

end
end LocaleLean.Integration.Conditioning
