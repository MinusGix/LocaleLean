/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Constructive.WeakRandom
import LocaleLean.Constructive.Kolmogorov

/-! # Quotients with canonical representatives

To join a sequence of classes in the quotient of a σ-frame one needs a representative of each
class at once. If the classes have canonical representatives (`Rep`) then nothing has to be
chosen, and the representatives form a σ-frame (`Rep.Space`). This covers

* open and closed sublocales (`openRep`, `closedRep`);
* congruences on a space with a countable base (`Base.repOf`). They have to be compatible with
  propositions, which is automatic with excluded middle (`Base.compatible_of_em`);
* the random part and the weak random part of the fair law on coin sequences, with no
  assumption.

So the space of random coins exists as a σ-frame without choice (`RandomCoins`), and it has no
points (`randomCoins_pointless`).
-/

open SigmaCompleteLattice SigmaSublocale

namespace Constructive
variable {X : Type*} [SigmaFrame X] {Z : SigmaSublocale X}

/-! ### The order of the quotient, on representatives -/

/-- The class of `x` is below the class of `y`. -/
def Below (Z : SigmaSublocale X) (x y : X) : Prop := Z.rel (x ⊓ y) x

namespace Below
variable {x y z : X}

theorem of_le (h : x ≤ y) : Below Z x y := by
  rw [Below, inf_eq_left.mpr h]; exact Z.refl _

theorem trans (h : Below Z x y) (k : Below Z y z) : Below Z x z := by
  have h1 := Z.inf_congr h (Z.refl z)
  have h2 := Z.inf_congr (Z.refl x) k
  rw [← inf_assoc] at h2
  exact Z.trans (Z.symm h1) (Z.trans h2 h)

theorem of_rel (h : Z.rel x y) : Below Z x y := by
  have k := Z.inf_congr (Z.refl x) (Z.symm h)
  rwa [inf_idem] at k

theorem antisymm (h : Below Z x y) (k : Below Z y x) : Z.rel x y := by
  rw [Below, inf_comm] at k
  exact Z.trans (Z.symm h) k

theorem inf (h : Below Z z x) (k : Below Z z y) : Below Z z (x ⊓ y) := by
  have l := Z.inf_congr h (Z.refl y)
  rw [inf_assoc] at l
  exact Z.trans l k

theorem σSup {f : ℕ → X} (h : ∀ n, Below Z (f n) y) : Below Z (σSup f) y := by
  rw [Below, SigmaFrame.σSup_inf_eq]
  exact Z.σSup_congr h

theorem inf_left (h : Below Z x y) (w : X) : Below Z (w ⊓ x) (w ⊓ y) :=
  inf (of_le inf_le_left) ((of_le inf_le_right).trans h)

end Below

/-! ### Canonical representatives -/

/-- A canonical representative for each class. -/
structure Rep (Z : SigmaSublocale X) where
  /-- The representative. -/
  rep : X → X
  rel (x : X) : Z.rel x (rep x)
  eq {x y : X} : Z.rel x y → rep x = rep y

namespace Rep
variable (R : Rep Z)

/-- The canonical representatives. -/
def Space (R : Rep Z) : Type _ := {x : X // R.rep x = x}

/-- The representative of `x`, as a member of the quotient. -/
def cls (x : X) : R.Space := ⟨R.rep x, (R.eq (R.rel x)).symm⟩

variable {R}

theorem cls_eq {x y : X} : R.cls x = R.cls y ↔ Z.rel x y :=
  ⟨fun h => Z.trans (R.rel x) (by
      rw [show R.rep x = R.rep y from congrArg Subtype.val h]; exact Z.symm (R.rel y)),
    fun h => Subtype.ext (R.eq h)⟩

theorem cls_val (x : R.Space) : R.cls x.1 = x := Subtype.ext x.2

theorem below_cls {x y : X} : Below Z (R.cls x).1 (R.cls y).1 ↔ Below Z x y :=
  ⟨fun h => ((Below.of_rel (R.rel x)).trans h).trans (.of_rel (Z.symm (R.rel y))),
    fun h => ((Below.of_rel (Z.symm (R.rel x))).trans h).trans (.of_rel (R.rel y))⟩

theorem below_val {x : X} {y : R.Space} : Below Z (R.cls x).1 y.1 ↔ Below Z x y.1 := by
  conv_lhs => rw [← cls_val y]
  exact below_cls

theorem val_below {x : R.Space} {y : X} : Below Z x.1 (R.cls y).1 ↔ Below Z x.1 y := by
  conv_lhs => rw [← cls_val x]
  exact below_cls

instance : PartialOrder R.Space where
  le x y := Below Z x.1 y.1
  le_refl _ := .of_le le_rfl
  le_trans _ _ _ h k := h.trans k
  le_antisymm x y h k := by rw [← cls_val x, ← cls_val y, cls_eq]; exact h.antisymm k

/-- **A quotient with canonical representatives is a σ-frame.** -/
instance : SigmaFrame R.Space where
  sup x y := R.cls (x.1 ⊔ y.1)
  le_sup_left _ _ := val_below.mpr (.of_le le_sup_left)
  le_sup_right _ _ := val_below.mpr (.of_le le_sup_right)
  sup_le x y z h k := below_val.mpr (by
    rw [sup_eq_σSup]
    refine .σSup fun n => ?_
    cases n with
    | zero => exact h
    | succ n => exact k)
  inf x y := R.cls (x.1 ⊓ y.1)
  inf_le_left _ _ := below_val.mpr (.of_le inf_le_left)
  inf_le_right _ _ := below_val.mpr (.of_le inf_le_right)
  le_inf _ _ _ h k := val_below.mpr (h.inf k)
  top := R.cls ⊤
  le_top _ := val_below.mpr (.of_le le_top)
  bot := R.cls ⊥
  bot_le _ := below_val.mpr (.of_le bot_le)
  σSup f := R.cls (σSup fun n => (f n).1)
  le_σSup f n := val_below.mpr (.of_le (le_σSup (fun n => (f n).1) n))
  σSup_le _ _ h := below_val.mpr (.σSup h)
  inf_σSup_le x f := by
    refine below_cls.mpr (((Below.of_rel (Z.symm (R.rel _))).inf_left x.1).trans ?_)
    rw [SigmaFrame.inf_σSup_eq]
    exact .of_rel (Z.σSup_congr fun n => R.rel _)

variable (R) in
/-- The quotient map. -/
def proj : X →σ R.Space where
  toFun := R.cls
  map_inf' x y := cls_eq.mpr (Z.inf_congr (R.rel x) (R.rel y))
  map_top' := rfl
  map_bot' := rfl
  map_σSup' f := cls_eq.mpr (Z.σSup_congr fun n => R.rel (f n))

theorem proj_eq {x y : X} : R.proj x = R.proj y ↔ Z.rel x y := cls_eq

theorem proj_surjective (x : R.Space) : ∃ y, R.proj y = x := ⟨x.1, cls_val x⟩

end Rep

/-- In an open sublocale, `x` is represented by its part inside `U`. -/
def openRep (U : X) : Rep (openSub U) where
  rep x := x ⊓ U
  rel x := show x ⊓ U = x ⊓ U ⊓ U by rw [inf_assoc, inf_idem]
  eq h := h

/-- In a closed sublocale, `x` is represented by its union with `U`. -/
def closedRep (U : X) : Rep (closedSub U) where
  rep x := x ⊔ U
  rel x := show x ⊔ U = x ⊔ U ⊔ U by rw [sup_assoc, sup_idem]
  eq h := h

/-! ### Spaces with a countable base -/

/-- A listed base, for a σ-frame in which each open has a part "where `p` holds". -/
structure Base (X : Type*) [SigmaFrame X] where
  /-- The basic opens. -/
  elt : ℕ → X
  /-- The part of an open where `p` holds. -/
  part : Prop → X → X
  part_le {p : Prop} {x y : X} : part p x ≤ y ↔ (p → x ≤ y)
  join (x : X) : x ≤ σSup fun k => part (elt k ≤ x) (elt k)

namespace Base
variable (B : Base X)

variable {B} in
theorem part_mono {p q : Prop} {x : X} (h : p → q) : B.part p x ≤ B.part q x :=
  B.part_le.mpr fun hp => B.part_le.mp le_rfl (h hp)

variable {B} in
theorem part_self {p : Prop} {x : X} : B.part p x ≤ x := B.part_le.mpr fun _ => le_rfl

/-- If `a` is below `b` as soon as `p` holds, then the part of `a` where `p` holds is below `b`. -/
def Compatible (Z : SigmaSublocale X) : Prop :=
  ∀ (p : Prop) (a b : X), (p → Below Z a b) → Below Z (B.part p a) b

/-- With excluded middle each congruence is compatible. -/
theorem compatible_of_em (em : ∀ p : Prop, p ∨ ¬ p) (Z : SigmaSublocale X) :
    B.Compatible Z := fun p _ _ h => (em p).elim
  (fun hp => (Below.of_le part_self).trans (h hp))
  fun hp => .of_le (B.part_le.mpr fun k => (hp k).elim)

/-- **A compatible congruence on a space with a countable base has canonical representatives**:
the join of the basic opens below the class. The base is listed once and for all, so nothing is
chosen. -/
def repOf {Z : SigmaSublocale X} (comp : B.Compatible Z) : Rep Z where
  rep x := σSup fun k => B.part (Below Z (B.elt k) x) (B.elt k)
  rel x := Below.antisymm
    (.of_le ((B.join x).trans (σSup_le_σSup fun _ => part_mono Below.of_le)))
    (.σSup fun _ => comp _ _ _ id)
  eq h := congrArg σSup <| funext fun k => congrArg (B.part · (B.elt k)) <| propext
    ⟨fun l => l.trans (.of_rel h), fun l => l.trans (.of_rel (Z.symm h))⟩

end Base

/-! ### Coin sequences -/

open CoinOpen LowerValuation

/-- The words are a base of the space of coin sequences. -/
def coinBase : Base CoinOpen where
  elt k := cylinder (word k)
  part p a := piece p [] a
  part_le := ⟨fun h hp v l => h v ⟨hp, List.nil_prefix, l⟩, fun h v l => h l.1 v l.2.2⟩
  join U v hv := by
    obtain ⟨n, rfl⟩ := word_surjective v
    refine .base ⟨n, ?_, List.nil_prefix, trivial, List.prefix_refl _, trivial⟩
    rintro _ ⟨_, ⟨u, rfl⟩, _⟩
    exact U.append u hv

/-- A fraction below the measure of an open is negative, or the open has a word. -/
theorem fair_lt_cases {V : CoinOpen} {n : ℕ} {k : ℤ} (h : (fair V).lt n k) :
    (∃ w, V.mem w) ∨ ∀ W, (fair W).lt n k := by
  obtain ⟨m, c, hc, l⟩ := h
  have l' : Many (fun v => False ∨ V.mem v) (n + m) c := l.mono fun _ => .inr
  exact l'.or_split.imp id fun none W => ⟨m, c, hc, .of_nonpos (none.empty fun _ => id)⟩

/-- An open inside the part where `p` holds has a negative fraction below it, or `p` holds. -/
theorem fair_lt_part {p : Prop} {a V : CoinOpen} (le : V ≤ piece p [] a) {n : ℕ} {k : ℤ}
    (h : (fair V).lt n k) : p ∨ ∀ W, (fair W).lt n k :=
  (fair_lt_cases h).imp_left fun ⟨w, hw⟩ => (le w hw).1

theorem piece_of {p : Prop} (hp : p) (a : CoinOpen) : piece p [] a = a :=
  le_antisymm (fun _ h => h.2.2) fun _ h => ⟨hp, List.nil_prefix, h⟩

theorem compatible_ran : coinBase.Compatible (ran fair fair_finite) := by
  intro p a b h n k l
  rcases fair_lt_part (sup_le inf_le_left le_rfl) l with hp | all
  · have e : coinBase.part p a = a := piece_of hp a
    rw [e] at l ⊢
    exact h hp n k l
  · exact all _

theorem compatible_weakRan : coinBase.Compatible (weakRan fair fair_finite) := by
  intro p a b h n k l
  rcases fair_lt_part (sup_le inf_le_left le_rfl) l with hp | all
  · have e : coinBase.part p a = a := piece_of hp a
    rw [e] at l ⊢
    exact h hp n k l
  · exact fun no => no (all _)

/-- **The space of random coins.** It is a σ-frame, without choice. -/
abbrev RandomCoins : Type := (coinBase.repOf compatible_ran).Space

/-- The space of weakly random coins. -/
abbrev WeakRandomCoins : Type := (coinBase.repOf compatible_weakRan).Space

/-- **The space of random coins has no points.** -/
theorem randomCoins_pointless (p : PointOf RandomCoins) : False := by
  refine random_pointless (p.comp (coinBase.repOf compatible_ran).proj) fun U V h k => ?_
  have e := Rep.proj_eq (R := coinBase.repOf compatible_ran).mpr h
  change p ((coinBase.repOf compatible_ran).proj V)
  rw [← e]
  exact k

end Constructive
