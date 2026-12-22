/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.Joinings

/-! # Common factors are regions of the product

A common factor of two systems is a third system to which both map (`CommonFactor`). The two
maps agree on a part of the product, their fibre product (`fibre`). Conversely a part `Z` of
the product has a largest pair of maps that agree on it: its opens are the pairs `(a, b)` such
that `a` in the first coordinate and `b` in the second are the same on `Z` (`Agreement`).

The two constructions are adjoint (`le_fibre_iff_exists`). If the two maps send `Z` into itself
then they act on the agreement of `Z`, and if `Z` carries a joining then the agreement is a
common factor (`Agreement.commonFactor`), contained in both systems (`Agreement.fst_injective`,
`Agreement.snd_injective`).

If the fibre product of a common factor carries a joining, and the factor has an event of
intermediate probability, then the systems are not disjoint
(`CommonFactor.not_disjoint`). A region is a fibre product exactly when it contains every
region with the same agreement (`isFibre_iff`). So the agreement for the product law is trivial
(`trivial_of_prod`).
-/

open scoped ENNReal SigmaFrame
open SigmaSublocale SigmaCompleteLattice SigmaFrame SigmaFrame.Tensor SigmaValuation
universe u

namespace Joinings
noncomputable section
variable {X Y W : Type u} [SigmaFrame X] [SigmaFrame Y] [SigmaFrame W]

/-- The pairs of opens that are the same on a part of the product. -/
def Agreement (Z : SigmaSublocale (X ⊗σ Y)) : Type u :=
  {p : X × Y // Z.rel (inl p.1) (inr p.2)}

namespace Agreement
variable (Z : SigmaSublocale (X ⊗σ Y))

instance : SigmaFrame (Agreement Z) where
  le p q := p.1 ≤ q.1
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h k := Subtype.ext (le_antisymm h k)
  sup p q := ⟨p.1 ⊔ q.1, by
    change Z.rel (inl (p.1.1 ⊔ q.1.1)) (inr (p.1.2 ⊔ q.1.2))
    rw [SigmaFrameHom.map_sup, SigmaFrameHom.map_sup]
    exact Z.sup_congr p.2 q.2⟩
  le_sup_left _ _ := le_sup_left (α := X × Y)
  le_sup_right _ _ := le_sup_right (α := X × Y)
  sup_le _ _ _ := sup_le (α := X × Y)
  inf p q := ⟨p.1 ⊓ q.1, by
    change Z.rel (inl (p.1.1 ⊓ q.1.1)) (inr (p.1.2 ⊓ q.1.2))
    rw [map_inf, map_inf]
    exact Z.inf_congr p.2 q.2⟩
  inf_le_left _ _ := inf_le_left (α := X × Y)
  inf_le_right _ _ := inf_le_right (α := X × Y)
  le_inf _ _ _ := le_inf (α := X × Y)
  top := ⟨⊤, by
    change Z.rel (inl ⊤) (inr ⊤)
    rw [map_top, map_top]; exact Z.refl _⟩
  le_top _ := le_top (α := X × Y)
  bot := ⟨⊥, by
    change Z.rel (inl ⊥) (inr ⊥)
    rw [SigmaFrameHom.map_bot, SigmaFrameHom.map_bot]; exact Z.refl _⟩
  bot_le _ := bot_le (α := X × Y)
  σSup s := ⟨(σSup fun n => (s n).1.1, σSup fun n => (s n).1.2), by
    change Z.rel (inl (σSup _)) (inr (σSup _))
    rw [SigmaFrameHom.map_σSup, SigmaFrameHom.map_σSup]
    exact Z.σSup_congr fun n => (s n).2⟩
  le_σSup s n := ⟨le_σSup (fun n => (s n).1.1) n, le_σSup (fun n => (s n).1.2) n⟩
  σSup_le _ _ h := ⟨σSup_le _ _ fun n => (h n).1, σSup_le _ _ fun n => (h n).2⟩
  inf_σSup_le p s := ⟨inf_σSup_le p.1.1 fun n => (s n).1.1, inf_σSup_le p.1.2 fun n => (s n).1.2⟩

/-- The map from the first system. -/
def fst : Agreement Z →σ X where
  toFun p := p.1.1
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl
  map_σSup' _ := rfl

/-- The map from the second system. -/
def snd : Agreement Z →σ Y where
  toFun p := p.1.2
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl
  map_σSup' _ := rfl

theorem rel (p : Agreement Z) : Z.rel (inl (fst Z p)) (inr (snd Z p)) := p.2

variable {Z}

/-- Two maps that agree on `Z` factor through the agreement of `Z`. -/
def lift (p : W →σ X) (q : W →σ Y) (h : ∀ w, Z.rel (inl (p w)) (inr (q w))) :
    W →σ Agreement Z where
  toFun w := ⟨(p w, q w), h w⟩
  map_inf' _ _ := Subtype.ext (Prod.ext (map_inf p _ _) (map_inf q _ _))
  map_top' := Subtype.ext (Prod.ext (map_top p) (map_top q))
  map_bot' := Subtype.ext (Prod.ext p.map_bot q.map_bot)
  map_σSup' _ := Subtype.ext (Prod.ext (p.map_σSup _) (q.map_σSup _))

end Agreement

/-- The part of the product on which two maps agree. -/
def fibre (p : W →σ X) (q : W →σ Y) : SigmaSublocale (X ⊗σ Y) :=
  SupSet.sSup {Z | ∀ w, Z.rel (inl (p w)) (inr (q w))}

theorem fibre_rel (p : W →σ X) (q : W →σ Y) (w : W) :
    (fibre p q).rel (inl (p w)) (inr (q w)) := fun _ hZ => hZ w

theorem le_fibre_iff {p : W →σ X} {q : W →σ Y} {Z : SigmaSublocale (X ⊗σ Y)} :
    Z ≤ fibre p q ↔ ∀ w, Z.rel (inl (p w)) (inr (q w)) :=
  ⟨fun h w => h _ _ (fibre_rel p q w), fun h => SigmaSublocale.le_sSup h⟩

/-- **The agreement of `Z` is the largest pair of maps that agree on `Z`.** -/
theorem le_fibre_iff_exists {p : W →σ X} {q : W →σ Y} {Z : SigmaSublocale (X ⊗σ Y)} :
    Z ≤ fibre p q ↔
      ∃ k : W →σ Agreement Z, (Agreement.fst Z).comp k = p ∧ (Agreement.snd Z).comp k = q := by
  rw [le_fibre_iff]
  constructor
  · exact fun h => ⟨Agreement.lift p q h, rfl, rfl⟩
  · rintro ⟨k, rfl, rfl⟩ w
    exact Agreement.rel Z (k w)

/-- A part lies in the fibre product of its own agreement. -/
theorem le_fibre_agreement (Z : SigmaSublocale (X ⊗σ Y)) :
    Z ≤ fibre (Agreement.fst Z) (Agreement.snd Z) := le_fibre_iff.mpr (Agreement.rel Z)

/-- **A part is a fibre product exactly when it contains every part with the same agreement.** -/
theorem isFibre_iff {Z : SigmaSublocale (X ⊗σ Y)} :
    (∃ (W : Type u) (_ : SigmaFrame W) (p : W →σ X) (q : W →σ Y), Z = fibre p q) ↔
      fibre (Agreement.fst Z) (Agreement.snd Z) ≤ Z := by
  constructor
  · rintro ⟨W, _, p, q, rfl⟩
    exact le_fibre_iff.mpr fun w => fibre_rel (Agreement.fst (fibre p q))
      (Agreement.snd (fibre p q)) ⟨(p w, q w), fibre_rel p q w⟩
  · exact fun h => ⟨_, inferInstance, _, _, le_antisymm (le_fibre_agreement Z) h⟩

/-- The part of the space of quadruples `((x, y), (x', y'))` where a pair lies in `Z`. -/
abbrev corner (a : X →σ (X ⊗σ Y) ⊗σ (X ⊗σ Y)) (b : Y →σ (X ⊗σ Y) ⊗σ (X ⊗σ Y))
    (Z : SigmaSublocale (X ⊗σ Y)) : SigmaSublocale ((X ⊗σ Y) ⊗σ (X ⊗σ Y)) :=
  pullback (lift a b) Z

/-- If `(x, y)`, `(x', y)` and `(x', y')` lie in `Z` then so does `(x, y')`. -/
def IsZigzagRegion (Z : SigmaSublocale (X ⊗σ Y)) : Prop :=
  corner (inl.comp inl) (inl.comp inr) Z ⊓ corner (inr.comp inl) (inl.comp inr) Z ⊓
    corner (inr.comp inl) (inr.comp inr) Z ≤ corner (inl.comp inl) (inr.comp inr) Z

/-- **Every fibre product satisfies the zigzag condition.** -/
theorem fibre_zigzag (p : W →σ X) (q : W →σ Y) : IsZigzagRegion (fibre p q) := by
  refine (gc_directImage_pullback _ _ _).mp (le_fibre_iff.mpr fun w => ?_)
  have at' {a : X →σ (X ⊗σ Y) ⊗σ (X ⊗σ Y)} {b : Y →σ (X ⊗σ Y) ⊗σ (X ⊗σ Y)}
      {C : SigmaSublocale ((X ⊗σ Y) ⊗σ (X ⊗σ Y))} (h : C ≤ corner a b (fibre p q)) :
      C.rel (a (p w)) (b (q w)) := by
    have k := h _ _ (pullback_of_rel (lift a b) (fibre_rel p q w))
    rwa [lift_inl, lift_inr] at k
  set C := corner (inl.comp inl) (inl.comp inr) (fibre p q) ⊓
    corner (inr.comp inl) (inl.comp inr) (fibre p q) ⊓
    corner (inr.comp inl) (inr.comp inr) (fibre p q)
  change C.rel (lift _ _ (inl (p w))) (lift _ _ (inr (q w)))
  rw [lift_inl, lift_inr]
  exact C.trans (C.trans (at' (inf_le_left.trans inf_le_left))
    (C.symm (at' (inf_le_left.trans inf_le_right)))) (at' inf_le_right)

/-- A system `W` to which two systems map, with the same law. -/
structure CommonFactor (W : Type u) [SigmaFrame W] (μ : SigmaValuation X) (ν : SigmaValuation Y)
    (f : X →σ X) (g : Y →σ Y) where
  /-- The map from the first system. -/
  left : W →σ X
  /-- The map from the second system. -/
  right : W →σ Y
  /-- The map of the factor. -/
  step : W →σ W
  left_step : ∀ w, left (step w) = f (left w)
  right_step : ∀ w, right (step w) = g (right w)
  same : ∀ w, μ (left w) = ν (right w)

variable {μ : SigmaValuation X} {ν : SigmaValuation Y} {f : X →σ X} {g : Y →σ Y}

/-- **The fibre product of a common factor is invariant.** -/
theorem CommonFactor.fibre_invariant (c : CommonFactor W μ ν f g) :
    fibre c.left c.right ≤ pullback (onFactors f g) (fibre c.left c.right) := by
  refine ((gc_directImage_pullback (onFactors f g)) _ _).mp (le_fibre_iff.mpr fun w => ?_)
  change (fibre c.left c.right).rel (onFactors f g (inl _)) (onFactors f g (inr _))
  rw [onFactors_inl, onFactors_inr, ← c.left_step, ← c.right_step]
  exact fibre_rel _ _ _

section Laws
variable [IsFiniteValuation μ] [IsFiniteValuation ν] (fx : IsFitted X) (fy : IsFitted Y)
  {ρ : SigmaValuation (X ⊗σ Y)} (j : IsJoining μ ν f g ρ)

include j in
omit [IsFiniteValuation ν] in
theorem IsJoining.finite : IsFiniteValuation ρ := ⟨by
  rw [← map_top (inl : X →σ X ⊗σ Y), j.left]; exact μ.measure_ne_top _⟩

include fx fy j in
omit [IsFiniteValuation ν] in
/-- Opens agree on the random part of a joining when they are equal almost surely. -/
theorem IsJoining.rel_iff (a : X) (b : Y) : (Random.ran ρ).rel (inl a) (inr b) ↔
    μ a = ρ (tmul a b) ∧ ν b = ρ (tmul a b) := by
  have := j.finite
  rw [Random.ran_rel_iff ρ (Tensor.isFitted fx fy), j.left, j.right, tmul_def]

variable {Z : SigmaSublocale (X ⊗σ Y)} (le : Random.ran ρ ≤ Z)

include fx fy j le in
omit [IsFiniteValuation ν] in
theorem Agreement.same (p : Agreement Z) : μ (fst Z p) = ν (snd Z p) := by
  obtain ⟨h, k⟩ := (j.rel_iff fx fy _ _).mp (le _ _ p.2)
  exact h.trans k.symm

/-- **A region that carries a joining has a common factor.** -/
def Agreement.commonFactor (inv : Z ≤ pullback (onFactors f g) Z) :
    CommonFactor (Agreement Z) μ ν f g where
  left := fst Z
  right := snd Z
  step := lift (f.comp (fst Z)) (g.comp (snd Z)) fun p => by
    have k := inv _ _ (pullback_of_rel (onFactors f g) p.2)
    rwa [onFactors_inl, onFactors_inr] at k
  left_step _ := rfl
  right_step _ := rfl
  same := Agreement.same fx fy j le

include fx fy j le in
omit [IsFiniteValuation ν] in
/-- If the second law is faithful then the first map determines the second. -/
theorem Agreement.fst_injective (faith : Random.IsFaithful ν) :
    Function.Injective (fst Z) := by
  intro p q e
  have := j.finite
  have r : (Random.ran ρ).rel (inr (snd Z p)) (inr (snd Z q)) :=
    ((Random.ran ρ).symm (le _ _ p.2)).trans
      (by change (Random.ran ρ).rel (inl (fst Z p)) _; rw [e]; exact le _ _ q.2)
  obtain ⟨h, k⟩ := (Random.ran_rel_iff ρ (Tensor.isFitted fx fy) _ _).mp r
  rw [← map_inf, j.right, j.right] at h k
  have e' : snd Z p = snd Z q :=
    (faith _ _ inf_le_left h.symm).symm.trans (faith _ _ inf_le_right k.symm)
  exact Subtype.ext (Prod.ext e e')

include fx fy j le in
omit [IsFiniteValuation ν] in
/-- If the first law is faithful then the second map determines the first. -/
theorem Agreement.snd_injective (faith : Random.IsFaithful μ) :
    Function.Injective (snd Z) := by
  intro p q e
  have := j.finite
  have r : (Random.ran ρ).rel (inl (fst Z p)) (inl (fst Z q)) :=
    (Random.ran ρ).trans (le _ _ p.2)
      (by
        change (Random.ran ρ).rel (inr (snd Z p)) _
        rw [e]
        exact (Random.ran ρ).symm (le _ _ q.2))
  obtain ⟨h, k⟩ := (Random.ran_rel_iff ρ (Tensor.isFitted fx fy) _ _).mp r
  rw [← map_inf, j.left, j.left] at h k
  have e' : fst Z p = fst Z q :=
    (faith _ _ inf_le_left h.symm).symm.trans (faith _ _ inf_le_right k.symm)
  exact Subtype.ext (Prod.ext e' e)

end Laws

variable [IsFiniteValuation μ] [IsFiniteValuation ν] (fx : IsFitted X) (fy : IsFitted Y)

/-- Disjoint systems have disjoint random systems. -/
theorem disjoint_random (pμ : ∀ u, μ (f u) = μ u) (pν : ∀ v, ν (g v) = ν v)
    (dis : AreDisjoint μ ν f g) :
    AreDisjoint (Random.quotientValuation μ fx) (Random.quotientValuation ν fy)
      (Random.mapReports fx fx f pμ) (Random.mapReports fy fy g pν) := by
  intro σ j
  have k := dis (σ.map (incl μ ν)) ⟨fun u => ?_, fun v => ?_, fun w => ?_⟩
  · refine map_injective incl_surjective fun w => ?_
    exact (congrArg (fun ρ : SigmaValuation (X ⊗σ Y) => ρ w) k).trans
      (randomProductLaw_incl fx fy w).symm
  · rw [map_apply, incl, onFactors_inl, j.left]; rfl
  · rw [map_apply, incl, onFactors_inr, j.right]; rfl
  · rw [map_apply, map_apply, ← randomPair_incl fx fy pμ pν]
    exact j.inv _

omit [IsFiniteValuation ν] in
include fx fy in
/-- Independent coordinates agree only on trivial events. -/
theorem trivial_of_prod (j : IsJoining μ ν f g (μ.prod ν)) {a : X} {b : Y}
    (h : (Random.ran (μ.prod ν)).rel (inl a) (inr b)) : μ a = 0 ∨ μ a = 1 := by
  obtain ⟨h, k⟩ := (j.rel_iff fx fy a b).mp h
  have e : ν b = μ a := k.trans h.symm
  rw [prod_tmul, e] at h
  by_cases z : μ a = 0
  · exact .inl z
  · exact .inr ((ENNReal.mul_right_inj z (μ.measure_ne_top a)).mp ((mul_one _).trans h)).symm

omit [IsFiniteValuation ν] in
include fx fy in
/-- **A proper region that contains the random part of the product law is not a fibre
product.** So it does not come from a common factor. -/
theorem fibre_eq_top (oμ : μ ⊤ = 1) (oν : ν ⊤ = 1) (faith : Random.IsFaithful μ)
    (faith' : Random.IsFaithful ν) {p : W →σ X} {q : W →σ Y}
    (le : Random.ran (μ.prod ν) ≤ fibre p q) : fibre p q = ⊤ := by
  refine top_le_iff.mp (le_fibre_iff.mpr fun w => ?_)
  have j : IsJoining μ ν (SigmaFrameHom.id) (SigmaFrameHom.id) (μ.prod ν) :=
    prod_isJoining (fun _ => rfl) (fun _ => rfl) oμ oν
  have r := le_fibre_iff.mp le w
  obtain ⟨h, k⟩ := (j.rel_iff fx fy _ _).mp r
  have e : ν (q w) = μ (p w) := k.trans h.symm
  have eq : (inl (p w) : X ⊗σ Y) = inr (q w) := by
    rcases trivial_of_prod fx fy j r with z | z
    · rw [← faith _ _ bot_le (μ.map_bot.trans z.symm),
        ← faith' _ _ bot_le (ν.map_bot.trans (e.trans z).symm), SigmaFrameHom.map_bot,
        SigmaFrameHom.map_bot]
    · rw [faith _ _ le_top (z.trans oμ.symm), faith' _ _ le_top ((e.trans z).trans oν.symm),
        map_top, map_top]
  rw [eq]
  exact SigmaSublocale.refl _ _

omit [IsFiniteValuation ν] in
include fx fy in
/-- **Disjoint systems have no nontrivial common factor**, among those whose fibre product
carries a joining. -/
theorem CommonFactor.not_disjoint (c : CommonFactor W μ ν f g) {ρ : SigmaValuation (X ⊗σ Y)}
    (j : IsJoining μ ν f g ρ) (le : Random.ran ρ ≤ fibre c.left c.right) {w : W}
    (h0 : μ (c.left w) ≠ 0) (h1 : μ (c.left w) ≠ 1) : ¬ AreDisjoint μ ν f g := by
  intro dis
  obtain rfl := dis ρ j
  exact (trivial_of_prod fx fy j (le_fibre_iff.mp le w)).elim h0 h1

end
end Joinings
