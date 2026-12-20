/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.NullTwins
import LocaleLean.Integration.ObservableClassification
import LocaleLean.Integration.ObservableMarks

/-! # Null automorphisms that do not extend

The null order of almost-open coin tests has a random factor and a
null-open factor. An arbitrary symmetry of the former acts while fixing
the latter pointwise. All ordinary points are in the fixed factor. An
ambient automorphism fixing these points would fix every observable.
-/

namespace CantorSpace.AlmostCoin
open SigmaSublocale SigmaValuation LocaleLean.Integration AlmostOpen Random NoAlarm
noncomputable section

abbrev RandomFactor := ↥(price.nullBelow R)
abbrev OpenFactor := ↥(price.inNullOpenBelow ⊤)

/-- The random factor is itself the original coin null order. -/
def randomFactor : NullPieces.Piece ≃o RandomFactor := by
  let f : RandomOpens ≃o R.Quotient := OrderIso.ofSurjective
    (OrderEmbedding.ofMapLEIff reports fun x y =>
      ⟨fun h => inf_eq_left.mp (reports_bijective.injective
        ((reports.map_inf x y).trans (inf_eq_left.mpr h))), fun h => reports.monotone h⟩)
    reports_bijective.surjective
  have fy := Conditioning.fitted_quotient fit R
  let ν := quotientValuation price fit
  have mark : f.sublocales (ran randomValuation) = ran ν := by
    rw [(ran_eq_top_iff _ random_fitted).mpr randomValuation_faithful, OrderIso.map_top,
      (ran_eq_top_iff _ fy).mpr (quotientValuation_faithful price fit)]
  exact (nullOrderIso _ _ random_fitted fy f.sublocales mark).trans
    (price.nullBelowIso R (fun _ _ h => measure_eq_of_ran_rel price fit h))

def zeroRandom : RandomFactor := ⟨⊥, price.outerSub_bot, bot_le⟩

def zeroOpen : OpenFactor :=
  ⟨⊥, ⟨⊥, price.map_bot, bot_le⟩, Set.mem_Iic.mpr le_top⟩

/-- Change only the random coordinate. -/
def act (e : RandomFactor ≃o RandomFactor) : Piece ≃o Piece :=
  factorization.symm.trans ((e.prodCongr (OrderIso.refl _)).trans factorization)

theorem act_pair (e : RandomFactor ≃o RandomFactor) (p : RandomFactor) (q : OpenFactor) :
    act e (factorization (p,q)) = factorization (e p,q) := by
  simp only [act, OrderIso.trans_apply, OrderIso.symm_apply_apply]
  rfl

theorem act_injective : Function.Injective act := by
  intro e f eq
  apply OrderIso.ext
  funext p
  have h := DFunLike.congr_fun eq (factorization (p, zeroOpen))
  rw [act_pair, act_pair] at h
  exact congrArg Prod.fst (factorization.injective h)

theorem act_fixed (e : RandomFactor ≃o RandomFactor) (p : Piece)
    (mem : p.val ∈ price.inNullOpen) : act e p = p := by
  have bottom (q : RandomFactor) : zeroRandom ≤ q := bot_le (a := q.val)
  have eq : e zeroRandom = zeroRandom :=
    le_antisymm (e.le_symm_apply.mp (bottom (e.symm zeroRandom))) (bottom _)
  let q : OpenFactor := ⟨p.val, mem, Set.mem_Iic.mpr le_top⟩
  have rep : p = factorization (zeroRandom, q) := by
    apply Subtype.ext
    change p.val = ⊥ ⊔ p.val
    rw [bot_sup_eq]
  rw [rep, act_pair, eq]

/-- A spatial open is the join of its evaluation points. -/
theorem points_le (U : Tests) (Z : Region)
    (sub : ∀ x ∈ U.val, SigmaSublocale.kernel (eval cantorMeasure x) ≤ Z) : openSub U ≤ Z := by
  intro a b h
  change a ⊓ U = b ⊓ U
  apply Subtype.ext
  ext x
  change x ∈ a.val ∧ x ∈ U.val ↔ x ∈ b.val ∧ x ∈ U.val
  by_cases hx : x ∈ U.val
  · rw [show (x ∈ a.val) = (x ∈ b.val) from sub x hx _ _ h]
  simp [hx]

/-- Thus the only ambient symmetry fixing the null-open factor is the identity. -/
theorem rigid (g : Region ≃o Region)
    (fix : ∀ Z ∈ price.inNullOpen, g Z = Z) : g = OrderIso.refl _ := by
  have fixed (x : Stream) : g (SigmaSublocale.kernel (eval cantorMeasure x)) =
      SigmaSublocale.kernel (eval cantorMeasure x) := by
    let U := nullClopen cantorMeasure (measurableSet_singleton x) (cantorMeasure_singleton x)
    exact fix _ ⟨U.elt, cantorMeasure_singleton x,
      (Point.kernel_le_open_iff _ _).mpr (Set.mem_singleton x)⟩
  apply Observable.iso_ext fit
  intro U
  change g (openSub U) = openSub U
  refine le_antisymm (g.le_symm_apply.mp (points_le U _ fun x hx => ?_))
    (points_le U _ fun x hx => ?_)
  · rw [g.le_symm_apply, fixed]
    exact (Point.kernel_le_open_iff _ _).mpr hx
  rw [← fixed x]
  exact g.monotone ((Point.kernel_le_open_iff _ _).mpr hx)

def Extends (e : Piece ≃o Piece) : Prop := ∃ g : Region ≃o Region,
  ∀ p : Piece, g p.val = (e p).val

theorem extends_iff (e : RandomFactor ≃o RandomFactor) :
    Extends (act e) ↔ e = OrderIso.refl _ := by
  have id : act (OrderIso.refl _) = OrderIso.refl _ := by
    apply OrderIso.ext
    funext z
    obtain ⟨⟨p,q⟩, rfl⟩ := factorization.surjective z
    exact act_pair _ p q
  refine ⟨?_, fun eq => ⟨OrderIso.refl _, by rw [eq, id]; intro p; rfl⟩⟩
  rintro ⟨g, hg⟩
  have eq : g = OrderIso.refl _ := by
    apply rigid
    intro Z h
    let p : Piece := ⟨Z, price.inNullOpen_null h⟩
    exact (hg p).trans (congrArg Subtype.val (act_fixed e p h))
  apply act_injective
  rw [id]
  apply OrderIso.ext
  funext p
  exact Subtype.ext ((hg p).symm.trans (DFunLike.congr_fun eq p.val))


/-- Continuum many nonextendible symmetries, all fixing the entire
null-open factor pointwise. -/
theorem many_nonextending :
    ∃ f : Set ℕ → (Piece ≃o Piece), Function.Injective f ∧
      ∀ s, ¬ Extends (f s) ∧ ∀ p : Piece, p.val ∈ price.inNullOpen → f s p = p := by
  obtain ⟨n, pick⟩ := NullPieces.arbitrary_tail (NullPieces.hasPatch_finite Set.finite_empty)
  let mask (s : Set ℕ) := insert n ((fun i => n + 1 + i) '' s)
  have tail (s : Set ℕ) : ∀ i < n, i ∉ mask s := by
    rintro i lt (rfl | ⟨j, _, rfl⟩)
    · omega
    change n + 1 + j < n at lt
    omega
  choose e _ _ pattern using fun s => pick (mask s) (tail s)
  let r (s) := (randomFactor.symm.trans (e s)).trans randomFactor
  have cancel (s : Set ℕ) (p : NullPieces.Piece) :
      r s (randomFactor p) = randomFactor (e s p) := by simp [r]
  have mem (s : Set ℕ) (i : ℕ) : openSub (NullPieces.bit (n + 1 + i)) ∈
      NullPieces.family (e s) ↔ i ∉ s := by
    rw [pattern]
    simp [mask, show n + 1 + i ≠ n by omega]
  refine ⟨fun s => act (r s), fun s t h => ?_, fun s => ⟨?_, act_fixed (r s)⟩⟩
  · have eq : e s = e t := by
      apply OrderIso.ext
      funext p
      apply randomFactor.injective
      rw [← cancel, ← cancel, act_injective h]
    ext i
    have test := mem s i
    rw [eq, mem t] at test
    exact not_iff_not.mp test.symm
  rw [extends_iff]
  intro eq
  have id : e s = OrderIso.refl _ := by
    apply OrderIso.ext
    funext p
    apply randomFactor.injective
    exact (cancel s p).symm.trans (DFunLike.congr_fun eq _)
  have bad := (pattern s n).mp
  have extid : NullPieces.extend (e s) = OrderIso.refl _ :=
    (NullPieces.extend_unique (e s) (OrderIso.refl _) (by rw [id]; intro p; rfl)).symm
  exact bad ⟨NullPieces.bit n, DFunLike.congr_fun extid _⟩ (Set.mem_insert _ _)

end
end CantorSpace.AlmostCoin
