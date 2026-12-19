/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.LocalAcquisition
import LocaleLean.Reals.InvOps
import LocaleLean.LowerReals.MulComparison

/-! # Localizing a price to an old cozero region

Multiplying by a known [0,1]-valued continuous function g preserves
all price information on {g > 0}, by pointfree inversion on the open
sublocale, and reveals only the constant zero on its closed complement.
This works for any family of unit prices, with no increase in its size.
-/

open scoped LocaleIntegral
namespace LocaleLean.Integration.Conditioning
open SigmaValuation SigmaCompleteLattice Reals TailLaw ReportFamily
open SigmaSublocale (IsFitted openSub closedSub)
noncomputable section
universe u v
variable {X Y B : Type u} [SigmaFrame X] [SigmaFrame Y] [SigmaFrame B]

theorem positive_le_nonzero : upperRay 0 ≤ nonzero := by
  unfold upperRay
  apply σSup_le
  intro n
  rw [gen_eq_σiSup_interp]
  apply σiSup_le
  rintro ⟨a, b⟩
  split
  next h =>
    let i : RealGen := (1 / b - 1, 1 / a + 1)
    have c : InvCond i (a, b) := ⟨.inl h.1, sub_one_lt _, lt_add_one _⟩
    exact (le_σiSup_of_cond (P := InvCond i) (fun j => gen j.1 j.2) _ c).trans
      (le_σiSup invFun i)
  exact bot_le

private theorem pb_mul (i : Y →σ B) (f g : C Y) :
    C.pullback i (f * g) = C.pullback i f * C.pullback i g :=
  C.comp_mul i f g

/-- If f times the known function g can be read through i, all
thresholds of f can be read through i on the positive part of g. -/
theorem read_product_locally (i : Y →σ B) (f : C B) (g h : C Y)
    (eq : f * C.pullback i g = C.pullback i h) (W : Reals) :
    f W ⊓ i (g (upperRay 0)) ∈ Set.range i := by
  let U := g (upperRay 0)
  let q := SigmaSublocale.Quotient.mkHom (openSub U)
  let r := SigmaSublocale.Quotient.mkHom (openSub (i U))
  let k : (openSub U).Quotient →σ (openSub (i U)).Quotient :=
    SigmaSublocale.Quotient.descend (r.comp i) (by
      intro V T e
      apply SigmaSublocale.Quotient.mk_eq_mk.mpr
      change V ⊓ U = T ⊓ U at e
      change i V ⊓ i U = i T ⊓ i U
      rw [← i.map_inf, ← i.map_inf, e])
  have over (p : C Y) :
      C.pullback k (C.pullback q p) = C.pullback r (C.pullback i p) := rfl
  have nz : NowhereZero (C.pullback q g) := by
    have top : q U = ⊤ := SigmaSublocale.Quotient.mk_eq_mk.mpr
      (show U ⊓ U = ⊤ ⊓ U by simp)
    exact top_unique (top.ge.trans (q.monotone (g.monotone positive_le_nonzero)))
  let t := C.inv (C.pullback q g) nz
  have cancel : C.pullback k (C.pullback q h * t) = C.pullback r f := by
    have eq' : C.pullback q g * t = 1 := C.mul_inv_eq_one _ nz
    rw [pb_mul, over, ← eq, pb_mul, ← over, mul_assoc, ← pb_mul, eq', C.one_def,
      C.pullback_ofReal, C.ofReal_one_eq_one, mul_one]
  obtain ⟨V, e⟩ : ∃ V, q V = (C.pullback q h * t) W := Quot.exists_rep _
  have same : i V ⊓ i U = f W ⊓ i U := by
    change (openSub (i U)).rel (i V) (f W)
    apply SigmaSublocale.Quotient.mk_eq_mk.mp
    change k (q V) = (C.pullback r f) W
    rw [e, ← cancel]
    rfl
  exact ⟨V ⊓ U, (i.map_inf _ _).trans same⟩

/-- Nothing else about f survives on the closed complement. -/
theorem product_off (j : X →σ B) (f : C B) (g : NonnegFunction B) (W : Reals) :
    (f * g.toC) W ⊔ g.toLower.above 0 = j ((0 : C X) W) ⊔ g.toLower.above 0 := by
  let D := g.toLower.above 0
  let r := SigmaSublocale.Quotient.mkHom (closedSub D)
  let h : NonnegFunction (closedSub D).Quotient := ⟨C.pullback r g.toC, lift_nonneg r g⟩
  have zero : h.toLower.above 0 = ⊥ :=
    SigmaSublocale.Quotient.mk_eq_mk.mpr
      (show D ⊔ D = ⊥ ⊔ D by simp)
  have e : h = 0 := by
    apply NonnegFunction.lowerEmbedding.injective
    change h.toLower = (0 : NonnegFunction _).toLower
    rw [NonnegFunction.toLower_zero]
    ext q
    rw [LowerFunction.zero_above]
    split
    next neg => exact h.toLower.negative q neg
    next pos => exact bot_unique ((h.toLower.antitone (not_lt.mp pos)).trans zero.le)
  have eq : C.pullback r g.toC = 0 := congrArg NonnegFunction.toC e
  have prod : C.pullback r (f * g.toC) = C.pullback r (C.pullback j 0) := by
    rw [pb_mul, eq, mul_zero, C.zero_def, C.zero_def, C.pullback_ofReal, C.pullback_ofReal]
  change (closedSub D).rel _ _
  exact SigmaSublocale.Quotient.mk_eq_mk.mp
    (congrArg (fun t : C (closedSub D).Quotient => t W) prod)

variable {μ : SigmaValuation X} [IsFiniteValuation μ] {fit : IsFitted X}
local notation "H" => Hull μ fit
local notation "J" => embed μ fit
open LowerFunction

theorem UnitPrice.mul {x y : L¹ₗ μ} (hx : UnitPrice fit x) (hy : UnitPrice fit y) :
    ∃ z, UnitPrice fit z ∧ price fit z = price fit x * price fit y := by
  obtain ⟨F, f, fx⟩ := hx
  obtain ⟨G, g, gy⟩ := hy
  have bound : (F.mul G).toLower ≤ 1 := by
    rw [NonnegFunction.toLower_mul]
    exact (LowerFunction.mul_mono f g).trans (one_mul _).le
  have fin : LayerIntegrable (mass μ fit) (F.mul G).toC := by
    rw [LayerIntegrable, abs_nonnegFunction]
    exact ne_top_of_le_ne_top (by rw [layerIntegral_one]; exact (mass μ fit).measure_ne_top _)
      (layerIntegral_mono _ bound)
  obtain ⟨z, hz, _⟩ := (exists_price_iff fit _).mpr fin
  exact ⟨z, ⟨_, bound, hz⟩, by rw [fx, gy]; exact hz⟩

theorem product_readable {S : Set H} (s : ReportFamily J S) {f g : C H}
    (hf : ∀ W, f W ∈ S) (hg : ∀ W, g W ∈ S) (W : Reals) :
    (f * g) W ∈ S := by
  obtain ⟨Y, _, i, inj, eq⟩ := report_range fit s
  rw [← eq] at hf hg ⊢
  obtain ⟨F, a⟩ := factors_through_range (h := f) inj (by rintro _ ⟨U, rfl⟩; exact hf U)
  obtain ⟨G, b⟩ := factors_through_range (h := g) inj (by rintro _ ⟨U, rfl⟩; exact hg U)
  have e : C.pullback i (F * G) = f * g := by
    rw [pb_mul, show C.pullback i F = f from SigmaFrameHom.ext a,
      show C.pullback i G = g from SigmaFrameHom.ext b]
  exact ⟨(F * G) W, congrArg (fun t : C H => t W) e⟩

open EventTask

/-- The bound on f ensures that the region where g is small gives
old evidence for every neighbourhood of zero in the new price. -/
private theorem product_interval (f g : NonnegFunction H) (bound : f.toLower ≤ 1)
    (old : ∀ W, g.toC W ∈ Set.range J) (p q : ℚ) :
    (f.mul g).toC (gen p q) ∈ (reveal (g.toLower.above 0)).val := by
  by_cases h : (p : ℝ) < 0 ∧ 0 < (q : ℝ)
  · apply reveal_iff.mpr
    have neg : p < 0 := by exact_mod_cast h.1
    have pos : 0 < q := by exact_mod_cast h.2
    have sub : f.mul g ≤ g := by
      rw [← NonnegFunction.toLower_le_iff, NonnegFunction.toLower_mul]
      exact (LowerFunction.mul_mono bound le_rfl).trans (one_mul _).le
    have le : g.toC (lowerRay q) ≤ (f.mul g).toC (gen p q) := by
      rw [gen_eq_upperRay_inf_lowerRay, SigmaFrameHom.map_inf,
        ← NonnegFunction.toLower_above, (f.mul g).toLower.negative p neg, top_inf_eq]
      exact sub.2 q
    have full : g.toC (lowerRay q) ⊔ g.toLower.above 0 = ⊤ := by
      rw [sup_comm, NonnegFunction.toLower_above, ← g.toC.map_sup, upperRay_sup_lowerRay_of_lt pos,
        g.toC.map_top]
    exact le_top.trans (full.ge.trans (sup_le_sup_right (old_le (old _) le) _))
  have e := product_off J f.toC g (gen p q)
  rw [C.zero_def, C.ofReal_gen_of_not_mem 0 _ _ h, (J).map_bot, bot_sup_eq] at e
  exact mem_reveal (le_sup_left.trans e.le)

theorem product_reveal (f g : NonnegFunction H) (bound : f.toLower ≤ 1)
    (old : ∀ W, g.toC W ∈ Set.range J) (W : Reals) :
    (f.toC * g.toC) W ∈ (reveal (g.toLower.above 0)).val := by
  classical
  have s := (reveal (g.toLower.above 0)).property.family fit
  have z : (⊥ : H) ∈ (reveal (g.toLower.above 0)).val := mem_reveal bot_le
  rw [eq_σiSup_gen_le W, SigmaFrameHom.map_σiSup]
  apply s.join
  intro n
  split
  next p _ =>
    dsimp only
    split
    · exact product_interval f g bound old _ _
    rw [SigmaFrameHom.map_bot]
    exact z
  exact z

theorem undo_product {S : Set H} (s : ReportFamily J S) (f g : C H)
    (gread : ∀ W, g W ∈ S) (prod : ∀ W, (f * g) W ∈ S) (W : Reals) :
    f W ⊓ g (upperRay 0) ∈ S := by
  obtain ⟨Y, _, i, inj, eq⟩ := report_range fit s
  rw [← eq] at gread prod ⊢
  obtain ⟨G, a⟩ := factors_through_range (h := g) inj (by rintro _ ⟨U, rfl⟩; exact gread U)
  obtain ⟨P, e⟩ := factors_through_range (h := f * g) inj (by rintro _ ⟨U, rfl⟩; exact prod U)
  have eq : f * C.pullback i G = C.pullback i P := by
    rw [show C.pullback i G = g from SigmaFrameHom.ext a]
    exact (SigmaFrameHom.ext e).symm
  simpa only [a] using read_product_locally i f G P eq W

private theorem cut_family {S : Set H} (s : ReportFamily J S) (U : X) :
    ReportFamily J {A | A ⊓ J U ∈ S} := by
  refine ⟨fun V => s.inf (s.old V) (s.old U), ?_, ?_⟩
  · intro F G hf hg
    change F ⊓ G ⊓ J U ∈ S
    simpa only [inf_inf_inf_comm F _ G, inf_idem] using
      s.inf (show F ⊓ J U ∈ S from hf) (show G ⊓ J U ∈ S from hg)
  intro f h
  change σSup f ⊓ J U ∈ S
  rw [SigmaFrame.σSup_inf_eq]
  exact s.join _ h

theorem localize_prices {ι : Type v} (x : ι → L¹ₗ μ) (hx : ∀ i, UnitPrice fit (x i))
    {U : X} (cz : IsCozero U) :
    ∃ y ∈ readable fit (Set.range J), price fit y (upperRay 0) = J U ∧
      ∃ t : ι → L¹ₗ μ, (∀ i, UnitPrice fit (t i) ∧
        price fit (t i) = price fit (x i) * price fit y) ∧
        priceReports fit t = localize (priceReports fit x) U := by
  obtain ⟨y, read, cut⟩ := cozero_price fit J cz
  choose t ht eq using fun i => UnitPrice.mul (hx i) read.1
  have s := (priceReports_refinement fit x).family fit
  have d := (priceReports_refinement fit t).family fit
  refine ⟨y, read, cut, t, fun i => ⟨ht i, eq i⟩, le_antisymm ?_ ?_⟩
  · apply priceReports_le fit (localize_family s)
    intro i W
    rw [eq i]
    refine ⟨product_readable s (fun V => Test.read i V)
      (fun V => (priceReports_refinement fit x).1 (read.2 V)) W, ?_⟩
    obtain ⟨F, f, fx⟩ := hx i
    obtain ⟨G, _, gy⟩ := read.1
    rw [← cut, fx, gy]
    exact product_reveal F G f (fun V => by rw [← gy]; exact read.2 V) W
  apply (localize_le_iff s d).mpr
  change priceReports fit x ⊆ {A | A ⊓ J U ∈ priceReports fit t}
  apply priceReports_le fit (cut_family d U)
  intro i W
  change price fit (x i) W ⊓ J U ∈ priceReports fit t
  rw [← cut]
  exact undo_product d _ _ (fun V => (priceReports_refinement fit t).1 (read.2 V))
    (fun V => by rw [← eq i]; exact Test.read i V) W

theorem PriceGenerated.localize {S : Set H} (h : PriceGenerated fit S)
    {U : X} (cz : IsCozero U) : PriceGenerated fit (EventTask.localize S U) := by
  have s := (h.refinement fit).family fit
  obtain ⟨_, _, _, t, _, eq⟩ :=
    localize_prices (fun x : readable fit S => x.val) (fun x => x.property.1) cz
  rw [(priceGenerated_iff fit s).mp h]
  exact ⟨_, t, eq.symm⟩

end
end LocaleLean.Integration.Conditioning
