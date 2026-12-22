/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.TwoErgodicLaws
import LocaleLean.SigmaFrame.TensorFitted

/-! # Joinings are the invariant laws of a pointless product

Let `f` and `g` be maps of two fitted σ-frames that preserve finite valuations `μ` and `ν`. A
*joining* is a valuation on the product that is invariant under both maps together and has
marginals `μ` and `ν` (`IsJoining`).

The ordinary product usually has many invariant laws with other marginals. The product of the
two random spaces has none. If both systems are ergodic, in the sense that `μ` is the only
invariant law of its mass inside its random part (`OnlyLaw`), then the invariant laws of the
right mass on the product of the random spaces are exactly the joinings (`joiningEquiv`).

So the systems are disjoint in the sense of Furstenberg exactly when the pointless product has
only one invariant law (`disjoint_iff_unique`). In that case every region of the pointless
product that the maps send into itself is null or contains the random part of the product law
(`zero_one_of_disjoint`). A system with an event of intermediate probability is never disjoint
from itself (`not_disjoint_self`).
-/

open scoped ENNReal SigmaFrame
open SigmaSublocale SigmaCompleteLattice SigmaFrame SigmaFrame.Tensor SigmaValuation
universe u

namespace Joinings
noncomputable section
/-- Products of σ-frames are stated for types with decidable equality. -/
scoped instance (priority := low) classicalDec (Z : Type u) : DecidableEq Z :=
  Classical.typeDecidableEq Z

variable {X Y : Type u} [SigmaFrame X] [SigmaFrame Y]

/-- A joining of two systems: an invariant law on the product with the given marginals. -/
structure IsJoining (μ : SigmaValuation X) (ν : SigmaValuation Y) (f : X →σ X) (g : Y →σ Y)
    (ρ : SigmaValuation (X ⊗σ Y)) : Prop where
  left : ∀ u, ρ (inl u) = μ u
  right : ∀ v, ρ (inr v) = ν v
  inv : ∀ w, ρ (onFactors f g w) = ρ w

/-- `μ` is the only invariant law of its mass that lies in its own random part. For a
measure-preserving map this is ergodicity. -/
def OnlyLaw (μ : SigmaValuation X) (f : X →σ X) : Prop :=
  ∀ l : SigmaValuation X, l ⊤ = μ ⊤ → Random.ran l ≤ Random.ran μ → (∀ u, l (f u) = l u) → l = μ

/-- The two systems have no joining but the product law. -/
def AreDisjoint (μ : SigmaValuation X) (ν : SigmaValuation Y) (f : X →σ X) (g : Y →σ Y) : Prop :=
  ∀ ρ, IsJoining μ ν f g ρ → ρ = μ.prod ν

section
variable {X' Y' : Type u} [SigmaFrame X'] [SigmaFrame Y']

theorem onFactors_inl (f : X →σ X') (g : Y →σ Y') (u : X) :
    onFactors f g (inl u) = inl (f u) := lift_inl _ _ _

theorem onFactors_inr (f : X →σ X') (g : Y →σ Y') (v : Y) :
    onFactors f g (inr v) = inr (g v) := lift_inr _ _ _

end

/-- Laws with the same values after a surjective map are equal. -/
theorem map_injective {A B : Type*} [SigmaFrame A] [SigmaFrame B] {q : A →σ B}
    (onto : Function.Surjective q) {ρ σ : SigmaValuation B} (h : ∀ a, ρ (q a) = σ (q a)) :
    ρ = σ :=
  SigmaValuation.ext fun b => by obtain ⟨a, rfl⟩ := onto b; exact h a

theorem mkHom_surjective {A : Type*} [SigmaFrame A] (Z : SigmaSublocale A) :
    Function.Surjective (SigmaSublocale.Quotient.mkHom Z) := by
  intro p
  induction p using SigmaSublocale.Quotient.inductionOn with
  | _ u => exact ⟨u, rfl⟩

variable {μ : SigmaValuation X} {ν : SigmaValuation Y} {f : X →σ X} {g : Y →σ Y}

/-- The product law is a joining. -/
theorem prod_isJoining (pμ : ∀ u, μ (f u) = μ u) (pν : ∀ v, ν (g v) = ν v)
    (oμ : μ ⊤ = 1) (oν : ν ⊤ = 1) : IsJoining μ ν f g (μ.prod ν) where
  left u := by
    have k := μ.prod_tmul ν u ⊤
    rwa [tmul_def, map_top, inf_top_eq, oν, mul_one] at k
  right v := by
    have k := μ.prod_tmul ν ⊤ v
    rwa [tmul_def, map_top, top_inf_eq, oμ, one_mul] at k
  inv := onFactors_mass f g pμ pν

variable [IsFiniteValuation μ] [IsFiniteValuation ν] (fx : IsFitted X) (fy : IsFitted Y)
  (pμ : ∀ u, μ (f u) = μ u) (pν : ∀ v, ν (g v) = ν v)

variable (μ ν) in
/-- The product of the two random spaces. -/
abbrev RandomProduct := (Random.ran μ).Quotient ⊗σ (Random.ran ν).Quotient

variable (μ ν) in
/-- The inclusion of the product of the random spaces. -/
def incl : X ⊗σ Y →σ RandomProduct μ ν :=
  onFactors (SigmaSublocale.Quotient.mkHom (Random.ran μ))
    (SigmaSublocale.Quotient.mkHom (Random.ran ν))

omit [IsFiniteValuation μ] [IsFiniteValuation ν] in
theorem incl_surjective : Function.Surjective (incl μ ν) :=
  onFactors_surjective _ _ (mkHom_surjective _) (mkHom_surjective _)

/-- Both maps together, on the product of the random spaces. -/
def randomPair : RandomProduct μ ν →σ RandomProduct μ ν :=
  onFactors (Random.mapReports fx fx f pμ) (Random.mapReports fy fy g pν)

theorem randomPair_incl (w : X ⊗σ Y) :
    randomPair fx fy pμ pν (incl μ ν w) = incl μ ν (onFactors f g w) := by
  have e : (randomPair fx fy pμ pν).comp (incl μ ν) =
      (incl μ ν).comp (onFactors f g) := by
    apply hom_ext <;> intro u <;> simp only [SigmaFrameHom.comp_apply, incl, randomPair]
    · rw [onFactors_inl, onFactors_inl, onFactors_inl, onFactors_inl]; rfl
    · rw [onFactors_inr, onFactors_inr, onFactors_inr, onFactors_inr]; rfl
  exact DFunLike.congr_fun e w

include fx fy in
/-- **A joining lives on the product of the random spaces.** -/
theorem exists_random {ρ : SigmaValuation (X ⊗σ Y)} (j : IsJoining μ ν f g ρ) :
    ∃ σ : SigmaValuation (RandomProduct μ ν), ∀ w, σ (incl μ ν w) = ρ w := by
  have fin : IsFiniteValuation ρ := ⟨by
    rw [← map_top (inl : X →σ X ⊗σ Y), j.left]; exact μ.measure_ne_top _⟩
  have fit := Tensor.isFitted fx fy
  -- both random spaces map to the random space of the joining
  let φ : RandomProduct μ ν →σ (Random.ran ρ).Quotient :=
    lift (Random.mapReports fx fit inl j.left) (Random.mapReports fy fit inr j.right)
  have e : φ.comp (incl μ ν) = SigmaSublocale.Quotient.mkHom (Random.ran ρ) := by
    apply hom_ext <;> intro u <;> simp only [SigmaFrameHom.comp_apply, incl, φ]
    · rw [onFactors_inl, lift_inl]; rfl
    · rw [onFactors_inr, lift_inr]; rfl
  refine ⟨(Random.quotientValuation ρ fit).map φ, fun w => ?_⟩
  rw [map_apply]
  exact congrArg (Random.quotientValuation ρ fit) (DFunLike.congr_fun e w)

omit [IsFiniteValuation ν] in
include fx in
/-- A law read through the random space charges nothing that `μ` ignores. -/
theorem ran_le_of_random (l : SigmaValuation X) (top : l ⊤ = μ ⊤)
    (σ : SigmaValuation (Random.ran μ).Quotient)
    (h : ∀ u, l u = σ (SigmaSublocale.Quotient.mk _ u)) :
    Random.ran l ≤ Random.ran μ := by
  have : IsFiniteValuation l := ⟨top.trans_ne (μ.measure_ne_top _)⟩
  refine (Random.ran_le_iff_full μ fx l).mpr fun u hu => ?_
  rw [h, h]
  refine congrArg σ (SigmaSublocale.Quotient.mk_eq_mk.mpr ((Random.ran_rel_iff μ fx _ _).mpr ?_))
  rw [inf_top_eq]
  exact ⟨rfl, hu.symm⟩

include fx fy in
/-- **An invariant law on the product of the random spaces is a joining**, if both systems are
ergodic. -/
theorem isJoining_of_random (eμ : OnlyLaw μ f) (eν : OnlyLaw ν g) (same : μ ⊤ = ν ⊤)
    {σ : SigmaValuation (RandomProduct μ ν)} (top : σ ⊤ = μ ⊤)
    (inv : ∀ w, σ (randomPair fx fy pμ pν w) = σ w) :
    IsJoining μ ν f g (σ.map (incl μ ν)) := by
  have hi (w) : σ.map (incl μ ν) (onFactors f g w) = σ.map (incl μ ν) w := by
    rw [map_apply, map_apply, ← randomPair_incl fx fy pμ pν, inv]
  have hl (u : X) : incl μ ν (inl u) = inl (SigmaSublocale.Quotient.mk (Random.ran μ) u) :=
    lift_inl _ _ _
  have hr (v : Y) : incl μ ν (inr v) = inr (SigmaSublocale.Quotient.mk (Random.ran ν) v) :=
    lift_inr _ _ _
  refine ⟨fun u => ?_, fun v => ?_, hi⟩
  · let l := (σ.map (incl μ ν)).map (inl : X →σ X ⊗σ Y)
    have lt : l ⊤ = μ ⊤ := by simp only [l, map_apply, map_top]; exact top
    refine congrArg (fun k : SigmaValuation X => k u) (eμ l lt
      (ran_le_of_random fx l lt (σ.map inl) fun u => ?_) fun u => ?_)
    · simp only [l, map_apply, hl]
    · have k := hi (inl u)
      rwa [onFactors_inl] at k
  · let l := (σ.map (incl μ ν)).map (inr : Y →σ X ⊗σ Y)
    have lt : l ⊤ = ν ⊤ := by simp only [l, map_apply, map_top]; exact top.trans same
    refine congrArg (fun k : SigmaValuation Y => k v) (eν l lt
      (ran_le_of_random fy l lt (σ.map inr) fun u => ?_) fun u => ?_)
    · simp only [l, map_apply, hr]
    · have k := hi (inr u)
      rwa [onFactors_inr] at k

/-- **Joinings are the invariant laws of the pointless product.** -/
def joiningEquiv (eμ : OnlyLaw μ f) (eν : OnlyLaw ν g) (same : μ ⊤ = ν ⊤) :
    {σ : SigmaValuation (RandomProduct μ ν) //
      σ ⊤ = μ ⊤ ∧ ∀ w, σ (randomPair fx fy pμ pν w) = σ w} ≃
    {ρ : SigmaValuation (X ⊗σ Y) // IsJoining μ ν f g ρ} :=
  Equiv.ofBijective
    (fun σ => ⟨σ.1.map (incl μ ν), isJoining_of_random fx fy pμ pν eμ eν same σ.2.1 σ.2.2⟩) <| by
    constructor
    · intro σ τ h
      refine Subtype.ext (map_injective incl_surjective fun w => ?_)
      exact congrArg (fun ρ : {ρ : SigmaValuation (X ⊗σ Y) // IsJoining μ ν f g ρ} => ρ.1 w) h
    · rintro ⟨ρ, j⟩
      obtain ⟨σ, hσ⟩ := exists_random fx fy j
      refine ⟨⟨σ, ?_, fun w => ?_⟩, Subtype.ext (SigmaValuation.ext hσ)⟩
      · rw [← map_top (incl μ ν), hσ, ← map_top (inl : X →σ X ⊗σ Y), j.left]
      · obtain ⟨w, rfl⟩ := incl_surjective w
        rw [randomPair_incl, hσ, hσ, j.inv]

/-- The product law on the product of the random spaces. -/
abbrev randomProductLaw : SigmaValuation (RandomProduct μ ν) :=
  (Random.quotientValuation μ fx).prod (Random.quotientValuation ν fy)

theorem randomProductLaw_incl (w : X ⊗σ Y) :
    randomProductLaw (μ := μ) (ν := ν) fx fy (incl μ ν w) = μ.prod ν w :=
  onFactors_mass _ _ (fun _ => rfl) (fun _ => rfl) w

/-- **Disjointness is unique ergodicity of the pointless product.** -/
theorem disjoint_iff_unique (eμ : OnlyLaw μ f) (eν : OnlyLaw ν g) (oμ : μ ⊤ = 1) (oν : ν ⊤ = 1) :
    AreDisjoint μ ν f g ↔ ∀ σ : SigmaValuation (RandomProduct μ ν), σ ⊤ = 1 →
      (∀ w, σ (randomPair fx fy pμ pν w) = σ w) → σ = randomProductLaw fx fy := by
  constructor
  · intro dis σ top inv
    have k := dis _ (isJoining_of_random fx fy pμ pν eμ eν (oμ.trans oν.symm)
      (top.trans oμ.symm) inv)
    refine map_injective incl_surjective fun w => ?_
    rw [randomProductLaw_incl, ← k, map_apply]
  · intro uniq ρ j
    obtain ⟨σ, hσ⟩ := exists_random fx fy j
    have e := uniq σ (by rw [← map_top (incl μ ν), hσ, ← map_top (inl : X →σ X ⊗σ Y), j.left, oμ])
      fun w => by
        obtain ⟨w, rfl⟩ := incl_surjective w
        rw [randomPair_incl, hσ, hσ, j.inv]
    refine SigmaValuation.ext fun w => ?_
    rw [← hσ, e, randomProductLaw_incl]

/-- **The zero-one law for disjoint systems.** Every region of the pointless product that the
two maps together send into itself is null or contains the random part of the product law. -/
theorem zero_one_of_disjoint (eμ : OnlyLaw μ f) (eν : OnlyLaw ν g) (oμ : μ ⊤ = 1) (oν : ν ⊤ = 1)
    (dis : AreDisjoint μ ν f g) {Z : SigmaSublocale (RandomProduct μ ν)}
    (st : Z ≤ pullback (randomPair fx fy pμ pν) Z) :
    (randomProductLaw fx fy).outerSub Z = 0 ∨ Random.ran (randomProductLaw fx fy) ≤ Z := by
  have top : randomProductLaw (μ := μ) (ν := ν) fx fy ⊤ = 1 := by
    rw [prod_top, Random.quotientValuation_top, Random.quotientValuation_top, oμ, oν, one_mul]
  refine zero_one_of_unique (a := fun _ : Unit => randomPair fx fy pμ pν)
    (Tensor.isFitted (LocaleLean.Integration.Conditioning.fitted_quotient fx _)
      (LocaleLean.Integration.Conditioning.fitted_quotient fy _)) (fun _ w => ?_)
    (fun σ h _ inv => ?_) (fun _ => st)
  · exact onFactors_mass _ _ (Random.mapReports_mass fx fx f pμ)
      (Random.mapReports_mass fy fy g pν) w
  · exact (disjoint_iff_unique fx fy pμ pν eμ eν oμ oν).mp dis σ (h.trans top) (inv ())

include fx fy in
/-- **The product of disjoint ergodic systems is ergodic.** -/
theorem onlyLaw_prod (eμ : OnlyLaw μ f) (eν : OnlyLaw ν g) (oμ : μ ⊤ = 1) (oν : ν ⊤ = 1)
    (dis : AreDisjoint μ ν f g) : OnlyLaw (μ.prod ν) (onFactors f g) := by
  intro l top le inv
  have one : μ.prod ν ⊤ = 1 := by rw [prod_top, oμ, oν, one_mul]
  have fp : IsFiniteValuation (μ.prod ν) := ⟨one.trans_ne ENNReal.one_ne_top⟩
  have fl : IsFiniteValuation l := ⟨top.trans_ne ((μ.prod ν).measure_ne_top _)⟩
  have full := (Random.ran_le_iff_full (μ.prod ν) (Tensor.isFitted fx fy) l).mp le
  have pl (u : X) : μ.prod ν (inl u) = μ u := by
    have k := μ.prod_tmul ν u ⊤
    rwa [tmul_def, map_top, inf_top_eq, oν, mul_one] at k
  have pr (v : Y) : μ.prod ν (inr v) = ν v := by
    have k := μ.prod_tmul ν ⊤ v
    rwa [tmul_def, map_top, top_inf_eq, oμ, one_mul] at k
  have tl : l.map inl ⊤ = μ ⊤ := by rw [map_apply, map_top, top, one, oμ]
  have tr : l.map inr ⊤ = ν ⊤ := by rw [map_apply, map_top, top, one, oν]
  have : IsFiniteValuation (l.map inl) := ⟨tl.trans_ne (μ.measure_ne_top _)⟩
  have : IsFiniteValuation (l.map inr) := ⟨tr.trans_ne (ν.measure_ne_top _)⟩
  refine dis l ⟨fun u => ?_, fun v => ?_, inv⟩
  · refine congrArg (fun k : SigmaValuation X => k u) (eμ (l.map inl) tl
      ((Random.ran_le_iff_full μ fx _).mpr fun u hu => ?_) fun u => ?_)
    · rw [map_apply, map_apply, map_top]
      exact full _ (by rw [pl, hu, oμ, one])
    · rw [map_apply, map_apply, ← onFactors_inl f g, inv]
  · refine congrArg (fun k : SigmaValuation Y => k v) (eν (l.map inr) tr
      ((Random.ran_le_iff_full ν fy _).mpr fun v hv => ?_) fun v => ?_)
    · rw [map_apply, map_apply, map_top]
      exact full _ (by rw [pr, hv, oν, one])
    · rw [map_apply, map_apply, ← onFactors_inr f g, inv]

omit [IsFiniteValuation μ] in
include pμ in
/-- **No system is disjoint from itself**, unless every event has probability zero or one. The
second joining runs two copies of the same system. -/
theorem not_disjoint_self {u : X} (fin : μ u ≠ ⊤) (h0 : μ u ≠ 0) (h1 : μ u ≠ 1) :
    ¬ AreDisjoint μ μ f f := by
  intro dis
  let copy : X ⊗σ X →σ X := lift SigmaFrameHom.id SigmaFrameHom.id
  have cl (v : X) : copy (inl v) = v := lift_inl _ _ _
  have cr (v : X) : copy (inr v) = v := lift_inr _ _ _
  have com (w) : copy (onFactors f f w) = f (copy w) := by
    have e : copy.comp (onFactors f f) = f.comp copy := by
      apply hom_ext <;> intro v <;> simp only [SigmaFrameHom.comp_apply]
      · rw [onFactors_inl, cl, cl]
      · rw [onFactors_inr, cr, cr]
    exact DFunLike.congr_fun e w
  have k := dis (μ.map copy) ⟨fun v => by rw [map_apply, cl], fun v => by rw [map_apply, cr],
    fun w => by rw [map_apply, map_apply, com, pμ]⟩
  have e := congrArg (fun ρ : SigmaValuation (X ⊗σ X) => ρ (tmul u u)) k
  simp only [map_apply, prod_tmul] at e
  rw [tmul_def, map_inf, cl, cr, inf_idem] at e
  exact h1 (((ENNReal.mul_right_inj h0 fin).mp ((mul_one _).trans e)).symm)

end
end Joinings
