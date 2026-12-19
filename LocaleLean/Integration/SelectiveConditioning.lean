/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ConditioningIteration
import LocaleLean.Integration.Pullback

/-! # Selective conditioning on disjoint regions

If every requested indicator vanishes on a region, all refined tests on
that region still come from the original σ-frame. Consequently a family
of locally undecidable events on disjoint regions can encode the entire
inclusion order of sets of requests.
-/

open scoped LocaleIntegral
namespace LocaleLean.Integration.Conditioning
open SigmaValuation SigmaCompleteLattice Reals
open SigmaSublocale (IsFitted)
noncomputable section
universe u v
variable {X : Type u} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]
  {ι : Type v} (fit : IsFitted X)

private theorem off_price {D E : X} (hd : E ⊓ D = ⊥) (W : Reals) :
    price fit (SignedLayer.event μ E) W ⊓ embed μ fit D =
      embed μ fit ((0 : C X) W) ⊓ embed μ fit D := by
  let b := embed μ fit
  let q := SigmaSublocale.Quotient.mkHom (SigmaSublocale.openSub (b D))
  obtain ⟨V, hc⟩ := complemented μ fit E
  let S : Clopen (Hull μ fit) := ⟨_, V, hc⟩
  have e : price fit (SignedLayer.event μ E) = S.χ :=
    Version.unique fit (faithful μ fit) (price_spec fit _) (event_version _ _ E hc)
  have hz : S.map q = ⊥ := by
    apply Clopen.ext
    change q (b E) = ⊥
    rw [← q.map_bot]
    apply SigmaSublocale.Quotient.mk_eq_mk.mpr
    change b E ⊓ b D = ⊥ ⊓ b D
    rw [← map_inf, hd, b.map_bot, bot_inf_eq]
  have r : C.pullback q S.χ = C.pullback q (C.pullback b 0) := by
    rw [Clopen.pullback_char, hz, Clopen.χ_bot, show C.pullback b 0 = 0 from
      C.pullback_ofReal b 0, show C.pullback q 0 = 0 from C.pullback_ofReal q 0]
  rw [e]
  exact SigmaSublocale.Quotient.mk_eq_mk.mp
    (show q (S.χ W) = q (b ((0 : C X) W)) from DFunLike.congr_fun r W)

variable (μ) in
def requests (E : ι → X) (S : Set ι) : S → L¹ₗ μ := fun i => SignedLayer.event μ (E i)

variable (μ) in
/-- Compare the generated opens inside the same measured hull. -/
def tests (E : ι → X) (S : Set ι) : Set (Hull μ fit) :=
  {A | Test fit (requests μ E S) A}

variable (μ) in
theorem tests_mono (E : ι → X) : Monotone (tests μ fit E) := by
  intro S T le A h
  change Test fit (requests μ E S) A at h
  change Test fit (requests μ E T) A
  induction h with
  | old U => exact .old U
  | read i W => exact Test.read (s := requests μ E T) ⟨i.val, le i.property⟩ W
  | meet _ _ a b => exact .meet a b
  | union _ _ a b => exact .union a b
  | join f _ ih => exact .join f ih

theorem off_requests {E : ι → X} {S : Set ι} {D : X}
    (off : ∀ i ∈ S, E i ⊓ D = ⊥) {A : Hull μ fit} (ha : A ∈ tests μ fit E S) :
    ∃ U, A ⊓ embed μ fit D = embed μ fit U := by
  change Test fit (requests μ E S) A at ha
  induction ha with
  | old U => exact ⟨U ⊓ D, (map_inf _ _ _).symm⟩
  | read i W =>
    exact ⟨_, (off_price fit (off _ i.property) W).trans (map_inf _ _ _).symm⟩
  | @meet a b _ _ ia ib =>
    obtain ⟨U, hu⟩ := ia
    obtain ⟨V, hv⟩ := ib
    exact ⟨U ⊓ V, by rw [inf_inf_distrib_right a b, hu, hv, map_inf]⟩
  | union _ _ ia ib =>
    obtain ⟨U, hu⟩ := ia
    obtain ⟨V, hv⟩ := ib
    exact ⟨U ⊔ V, by rw [inf_sup_right, hu, hv, SigmaFrameHom.map_sup]⟩
  | join f _ ih =>
    choose U hu using ih
    exact ⟨σSup U, by rw [SigmaFrame.σSup_inf_eq, funext hu, SigmaFrameHom.map_σSup]⟩

variable (μ) in
def widen (E : ι → X) {S T : Set ι} (le : S ⊆ T) :
    Space fit (requests μ E S) →σ Space fit (requests μ E T) where
  toFun A := ⟨A.val, tests_mono μ fit E le A.property⟩
  map_inf' _ _ := rfl
  map_bot' := rfl
  map_top' := rfl
  map_σSup' _ := rfl

variable (μ) in
theorem request_decided {E : ι → X} {S : Set ι} {i : ι} (hi : i ∈ S) :
    IsComplemented (base fit (requests μ E S) (E i)) :=
  ⟨_, event_complement fit (fitted fit _) (law_faithful fit _) _ _ (E i)
    (readout_version fit (requests μ E S) ⟨i, hi⟩)⟩

private theorem map_decided {Y Z : Type u} [SigmaFrame Y] [SigmaFrame Z] (k : Y →σ Z)
    {U : Y} (h : IsComplemented U) : IsComplemented (k U) := by
  obtain ⟨V, c⟩ := h
  exact ⟨_, (Clopen.map k ⟨U, V, c⟩).isCompl'⟩

section
variable {Y : Type u} [SigmaFrame Y] {ν : SigmaValuation Y} [IsFiniteValuation ν]
  (fy : IsFitted Y) (hν : Random.IsFaithful ν)

include fy hν in
theorem request_factors (h : X →σ Y) (hm : ∀ U, ν (h U) = μ U)
    {E : ι → X} {S : Set ι} (dec : ∀ i ∈ S, IsComplemented (h (E i))) :
    ∃! k : Space fit (requests μ E S) →σ Y,
      (∀ U, k (base fit (requests μ E S) U) = h U) ∧
      ∀ A, ν (k A) = law fit (requests μ E S) A := by
  choose V hv using fun i : S => dec i i.property
  exact factors fit _ fy hν h hm (fun i => _) (fun i => event_version h hm _ (hv i))

include fy hν in
/-- Inserting one request has exactly the universal property of
`oneEvent` on the current space, over all the current tests. -/
theorem insert_factors_iff (E : ι → X) (S : Set ι) (i : ι)
    (h : Space fit (requests μ E S) →σ Y)
    (hm : ∀ A, ν (h A) = law fit (requests μ E S) A) :
    (∃! k : Space fit (requests μ E (insert i S)) →σ Y,
      (∀ A, k (widen μ fit E (Set.subset_insert i S) A) = h A) ∧
      ∀ B, ν (k B) = law fit (requests μ E (insert i S)) B) ↔
    IsComplemented (h (base fit (requests μ E S) (E i))) := by
  let w := widen μ fit E (Set.subset_insert i S)
  let b := base fit (requests μ E S)
  constructor
  · rintro ⟨k, ⟨hk, _⟩, _⟩
    rw [← hk]
    exact map_decided k (request_decided μ fit (E := E) (Set.mem_insert i S))
  intro hi
  have m (U) : ν ((h.comp b) U) = μ U := (hm _).trans (law_base fit _ U)
  have d (j) (hj : j ∈ S) : IsComplemented ((h.comp b) (E j)) :=
    map_decided h (request_decided μ fit (E := E) hj)
  have d' (j) (hj : j ∈ insert i S) : IsComplemented ((h.comp b) (E j)) := by
    rcases hj with rfl | hj
    · exact hi
    · exact d j hj
  have ex := request_factors fit fy hν _ m d'
  obtain ⟨k, ⟨kb, km⟩⟩ := ex.exists
  have eq : k.comp w = h :=
    (request_factors fit fy hν _ m d).unique
      ⟨kb, fun A => km (w A)⟩ ⟨fun _ => rfl, hm⟩
  refine ⟨k, ⟨fun A => DFunLike.congr_fun eq A, km⟩, ?_⟩
  rintro l ⟨lb, lm⟩
  exact ex.unique ⟨fun U => lb (b U), lm⟩ ⟨kb, km⟩

end

variable (μ) in
/-- The iterated single-event construction and the enlarged family are
isomorphic over the current space, with the same law. -/
theorem insert_iso (E : ι → X) (S : Set ι) (i : ι) :
    let s := requests μ E S
    let t := requests μ E (insert i S)
    let p := oneEvent (law fit s) (base fit s (E i))
    ∃ k : Space (fitted fit s) p →σ Space fit t,
      Function.Bijective k ∧
      k.comp (base (fitted fit s) p) = widen μ fit E (Set.subset_insert i S) ∧
      ∀ A, law fit t (k A) = law (fitted fit s) p A := by
  intro s t p
  let fs := fitted fit s
  let U := base fit s (E i)
  let w := widen μ fit E (Set.subset_insert i S)
  let b := base fs p
  have wm (A) : law fit t (w A) = law fit s A := rfl
  have cw : IsComplemented (w U) :=
    request_decided μ fit (E := E) (Set.mem_insert i S)
  have cb : IsComplemented (b U) := ⟨_, new_complement (law fit s) fs U⟩
  obtain ⟨k, ⟨kb, km⟩⟩ :=
    ((factors_iff_complement fs (fitted fit t) (law_faithful fit t) w wm U).mpr cw).exists
  obtain ⟨l, ⟨lw, lm⟩⟩ :=
    ((insert_factors_iff fit (fitted fs p) (law_faithful fs p) E S i b
      (law_base fs p)).mpr cb).exists
  have lk : l.comp k = SigmaFrameHom.id :=
    ((factors_iff_complement fs (fitted fs p) (law_faithful fs p) b
      (law_base fs p) U).mpr cb).unique
      ⟨fun A => (congrArg l (kb A)).trans (lw A), fun A => (lm _).trans (km A)⟩
      ⟨fun _ => rfl, fun _ => rfl⟩
  have kl : k.comp l = SigmaFrameHom.id :=
    ((insert_factors_iff fit (fitted fit t) (law_faithful fit t) E S i w wm).mpr cw).unique
      ⟨fun A => (congrArg k (lw A)).trans (kb A), fun A => (km _).trans (lm A)⟩
      ⟨fun _ => rfl, fun _ => rfl⟩
  have left : Function.LeftInverse l k := fun A => DFunLike.congr_fun lk A
  have right : Function.RightInverse l k := fun A => DFunLike.congr_fun kl A
  exact ⟨k, ⟨left.injective, right.surjective⟩, DFunLike.ext _ _ kb, km⟩

/-- Each event is dense and proper in its own region. -/
structure LocalAlarms (D E : ι → X) : Prop where
  inside : ∀ i, E i ≤ D i
  proper : ∀ i, E i ≠ D i
  dense : ∀ i V, V ≤ D i → E i ⊓ V = ⊥ → V = ⊥
  separate : ∀ i j, i ≠ j → E i ⊓ D j = ⊥

namespace LocalAlarms
variable {D E : ι → X} (a : LocalAlarms D E) (hμ : Random.IsFaithful μ)

include a hμ in
theorem decides_iff (S : Set ι) (i : ι) :
    IsComplemented (base fit (requests μ E S) (E i)) ↔ i ∈ S := by
  constructor
  · rintro ⟨V, c⟩
    by_contra hi
    let b := embed μ fit
    let j := incl fit (requests μ E S)
    have inj := injective_of_faithful μ fit hμ
    obtain ⟨W, hw⟩ := off_requests (μ := μ) fit (D := D i) (E := E) (S := S)
      (fun k hk => a.separate k i (fun e => hi (e ▸ hk))) (A := j V) V.property
    have bot : b (E i) ⊓ j V = ⊥ :=
      (j.map_inf _ _).symm.trans ((congrArg j c.inf_eq_bot).trans j.map_bot)
    have top : b (E i) ⊔ j V = ⊤ :=
      (j.map_sup _ _).symm.trans ((congrArg j c.sup_eq_top).trans j.map_top)
    change j V ⊓ b (D i) = b W at hw
    have le : W ≤ D i := by
      apply inf_eq_left.mp
      apply inj
      rw [map_inf, ← hw, inf_assoc, inf_idem]
    have hz : W = ⊥ := a.dense i W le (inj (by
      rw [map_inf, ← hw, ← inf_assoc, bot, bot_inf_eq, b.map_bot]))
    have eq := congrArg (fun U => U ⊓ b (D i)) top
    rw [inf_sup_right, hw, hz, b.map_bot, sup_bot_eq, top_inf_eq,
      inf_eq_left.mpr (b.monotone (a.inside i))] at eq
    exact a.proper i (inj eq)
  · exact request_decided μ fit

include a hμ in
theorem tests_subset_iff (S T : Set ι) :
    tests μ fit E S ⊆ tests μ fit E T ↔ S ⊆ T := by
  refine ⟨fun h i hi => (a.decides_iff fit hμ T i).mp ?_, fun h => tests_mono μ fit E h⟩
  obtain ⟨V, c⟩ := (a.decides_iff fit hμ S i).mpr hi
  let W : Space fit (requests μ E T) := ⟨V.val, h V.property⟩
  have inj := incl_injective fit (requests μ E T)
  let j := incl fit (requests μ E S)
  refine ⟨W, disjoint_iff.mpr (inj ?_), codisjoint_iff.mpr (inj ?_)⟩
  · exact congrArg j c.inf_eq_bot
  · exact congrArg j c.sup_eq_top

include a hμ in
theorem insert_strict (S : Set ι) {i : ι} (hi : i ∉ S) :
    tests μ fit E S ⊂ tests μ fit E (insert i S) :=
  ⟨tests_mono μ fit E (Set.subset_insert i S), fun h =>
    hi ((a.tests_subset_iff fit hμ _ _).mp h (Set.mem_insert i S))⟩

end LocalAlarms
end
end LocaleLean.Integration.Conditioning
