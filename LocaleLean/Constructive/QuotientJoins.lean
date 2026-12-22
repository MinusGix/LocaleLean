/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Constructive.Completion

/-! # What joins in quotients cost

Do sequences of classes have joins, for every congruence on every σ-frame? The question is about
choice, not about excluded middle. Countable choice is enough, but it asks for too much. The
exact price (`quotientsComplete_iff`) is *countable multiple choice*: for a sequence of inhabited
sets there is a hereditarily countable set that meets each of them.

A set is *hereditarily countable* (`HereditarilyCountable`) if it can be built from the empty set
and one-point sets by unions of sequences. This differs from being countable, because without
choice a union of countably many countable sets need not be countable.

For sequences of finite or countable sets the principle is free (`multipleChoice_of_countable`):
take the union of all of them. So the only quotients at risk are those where the classes in a
sequence have no countable families of representatives.

The same principle says that the image of a σ-frame homomorphism is closed under countable
joins (`imagesClosed_iff_quotientsComplete`).
-/

open SigmaCompleteLattice SigmaSublocale

namespace Constructive

/-- Each quotient of a σ-frame has joins of sequences: the classes are the whole completed
quotient. -/
def QuotientsComplete : Prop :=
  ∀ (X : Type) [SigmaFrame X] (Z : SigmaSublocale X) (I : Completion Z), ∃ x, eta Z x = I

/-- The image of a homomorphism is closed under countable joins. -/
def ImagesClosed : Prop :=
  ∀ (X Y : Type) [SigmaFrame X] [SigmaFrame Y] (h : X →σ Y) (y : ℕ → Y),
    (∀ n, ∃ x, h x = y n) → ∃ x, h x = σSup y

/-- The congruence that identifies opens with the same image. -/
def kernel {X Y : Type} [SigmaFrame X] [SigmaFrame Y] (h : X →σ Y) : SigmaSublocale X where
  rel a b := h a = h b
  equiv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  inf_congr p q := by rw [SigmaFrameHom.map_inf, SigmaFrameHom.map_inf, p, q]
  σSup_congr p := by
    rw [SigmaFrameHom.map_σSup, SigmaFrameHom.map_σSup]
    exact congrArg σSup (funext p)

theorem imagesClosed_iff_quotientsComplete : ImagesClosed ↔ QuotientsComplete := by
  constructor
  · exact fun h X _ Z => eta_surjective_iff.mpr fun J hJ => h X _ (eta Z) J hJ
  · intro q X Y _ _ h y hy
    have below {a b : X} : Below (kernel h) a b ↔ h a ≤ h b := by
      change h (a ⊓ b) = h a ↔ _
      rw [SigmaFrameHom.map_inf, inf_eq_left]
    -- The ideal of a member of the image is defined without choosing a preimage.
    let J (n : ℕ) : Ideal (kernel h) :=
      ⟨fun x => h x ≤ y n, by rw [SigmaFrameHom.map_bot]; exact bot_le, fun f x hf le => by
        refine (below.mp le).trans ?_
        rw [SigmaFrameHom.map_σSup]
        exact σSup_le _ _ hf⟩
    have hJ (n : ℕ) : ∃ x, Ideal.principal (kernel h) x = J n := by
      obtain ⟨x, hx⟩ := hy n
      refine ⟨x, Ideal.ext (funext fun z => propext ?_)⟩
      change Below (kernel h) z x ↔ h z ≤ y n
      rw [below, hx]
    let J' (n : ℕ) : Completion (kernel h) := ⟨J n, .base (hJ n)⟩
    obtain ⟨x, hx⟩ := q X (kernel h) (σSup J')
    have hx : Ideal.principal (kernel h) x = σSup J := congrArg Subtype.val hx
    refine ⟨x, le_antisymm ?_ (σSup_le _ _ fun n => ?_)⟩
    · have k : Closure (kernel h) (fun z => ∃ n, (J n).mem z) x :=
        Ideal.principal_le.mp hx.le
      have key (z : X) (k : Closure (kernel h) (fun z => ∃ n, (J n).mem z) z) :
          h z ≤ σSup y := by
        induction k with
        | base k => obtain ⟨n, k⟩ := k; exact le_trans k (le_σSup y n)
        | bot => rw [SigmaFrameHom.map_bot]; exact bot_le
        | closed f _ le ih =>
          refine (below.mp le).trans ?_
          rw [SigmaFrameHom.map_σSup]
          exact σSup_le _ _ ih
      exact key x k
    · obtain ⟨z, hz⟩ := hy n
      rw [← hz]
      refine below.mp (hx.ge z (.base ⟨n, ?_⟩))
      exact hz.le

/-! ### Multiple choice -/

/-- Sets built from the empty set and one-point sets by unions of sequences. -/
inductive HereditarilyCountable {E : Type} : (E → Prop) → Prop
  | empty : HereditarilyCountable fun _ => False
  | single (a : E) : HereditarilyCountable fun e => e = a
  | union (T : ℕ → E → Prop) :
      (∀ n, HereditarilyCountable (T n)) → HereditarilyCountable fun e => ∃ n, T n e

/-- **Countable multiple choice.** For each sequence of inhabited sets there is a hereditarily
countable set that meets each of them. -/
def CountableMultipleChoice : Prop :=
  ∀ A : ℕ → Type, (∀ n, Nonempty (A n)) →
    ∃ T : (Σ n, A n) → Prop, HereditarilyCountable T ∧ ∀ n, ∃ a, T ⟨n, a⟩

/-- Countable choice. -/
def CountableChoice : Prop :=
  ∀ A : ℕ → Type, (∀ n, Nonempty (A n)) → Nonempty (∀ n, A n)

theorem multipleChoice_of_choice (cc : CountableChoice) : CountableMultipleChoice := by
  intro A hA
  obtain ⟨f⟩ := cc A hA
  exact ⟨_, .union (fun n e => e = ⟨n, f n⟩) fun n => .single _, fun n => ⟨f n, n, rfl⟩⟩

theorem HereditarilyCountable.congr {E : Type} {T R : E → Prop} (h : HereditarilyCountable T)
    (e : ∀ x, R x ↔ T x) : HereditarilyCountable R := by
  rwa [show R = T from funext fun x => propext (e x)]

theorem HereditarilyCountable.map {E F : Type} (f : E → F) {T : E → Prop}
    (h : HereditarilyCountable T) : HereditarilyCountable fun y => ∃ e, T e ∧ y = f e := by
  induction h with
  | empty => exact HereditarilyCountable.empty.congr fun y => ⟨fun ⟨_, h, _⟩ => h, False.elim⟩
  | single a =>
    exact (HereditarilyCountable.single (f a)).congr fun y =>
      ⟨fun ⟨_, h, k⟩ => h ▸ k, fun k => ⟨a, rfl, k⟩⟩
  | union T _ ih =>
    exact (HereditarilyCountable.union _ ih).congr fun y =>
      ⟨fun ⟨e, ⟨n, h⟩, k⟩ => ⟨n, e, h, k⟩, fun ⟨n, e, h, k⟩ => ⟨e, ⟨n, h⟩, k⟩⟩

/-- **The principle is free for countable sets.** -/
theorem multipleChoice_of_countable (A : ℕ → Type) (hA : ∀ n, Nonempty (A n))
    (small : ∀ n, HereditarilyCountable fun _ : A n => True) :
    ∃ T : (Σ n, A n) → Prop, HereditarilyCountable T ∧ ∀ n, ∃ a, T ⟨n, a⟩ :=
  ⟨_, .union _ fun n => (small n).map fun a => (⟨n, a⟩ : Σ n, A n), fun n =>
    (hA n).elim fun a => ⟨a, n, a, trivial, rfl⟩⟩

/-- **Multiple choice gives joins in quotients.** The representatives in a hereditarily countable
set can be joined, step by step. Each join is unique, so nothing is chosen. -/
theorem imagesClosed_of_multipleChoice (uc : UniqueChoice) (mc : CountableMultipleChoice) :
    ImagesClosed := by
  intro X Y _ _ h y hy
  obtain ⟨T, hT, meets⟩ := mc (fun n => {x : X // h x = y n}) fun n =>
    (hy n).elim fun x hx => ⟨⟨x, hx⟩⟩
  let Join (T : (Σ n, {x : X // h x = y n}) → Prop) (x : X) : Prop :=
    (∀ e, T e → e.2.1 ≤ x) ∧ ∀ z, (∀ e, T e → e.2.1 ≤ z) → x ≤ z
  have unique {T x z} (hx : Join T x) (hz : Join T z) : z = x :=
    le_antisymm (hz.2 _ hx.1) (hx.2 _ hz.1)
  have key : ∃ x, Join T x ∧ h x ≤ σSup y := by
    clear meets
    induction hT with
    | empty =>
      exact ⟨⊥, ⟨fun _ => False.elim, fun _ _ => bot_le⟩, by
        rw [SigmaFrameHom.map_bot]; exact bot_le⟩
    | single a =>
      refine ⟨a.2.1, ⟨fun e he => by rw [he], fun z k => k a rfl⟩, ?_⟩
      rw [a.2.2]
      exact le_σSup y a.1
    | union T _ ih =>
      obtain ⟨f, hf⟩ := uc ℕ X (fun n x => Join (T n) x ∧ h x ≤ σSup y) fun n =>
        (ih n).imp fun x hx => ⟨hx, fun c hc => unique hx.1 hc.1⟩
      refine ⟨σSup f, ⟨fun e ⟨n, he⟩ => ((hf n).1.1 e he).trans (le_σSup f n), fun z k =>
        σSup_le _ _ fun n => (hf n).1.2 z fun e he => k e ⟨n, he⟩⟩, ?_⟩
      rw [SigmaFrameHom.map_σSup]
      exact σSup_le _ _ fun n => (hf n).2
  obtain ⟨x, hx, le⟩ := key
  refine ⟨x, le_antisymm le (σSup_le _ _ fun n => ?_)⟩
  obtain ⟨a, ha⟩ := meets n
  rw [← a.2]
  exact h.monotone (hx.1 _ ha)

/-! ### The principle is necessary -/

/-- The σ-frame of sets of points of `P`. -/
def Pred (P : Type) : Type := P → Prop

namespace Pred
variable {P : Type}

instance : PartialOrder (Pred P) where
  le U V := ∀ p, U p → V p
  le_refl _ _ h := h
  le_trans _ _ _ f g p h := g p (f p h)
  le_antisymm _ _ f g := funext fun p => propext ⟨f p, g p⟩

instance : SigmaFrame (Pred P) where
  sup U V p := U p ∨ V p
  le_sup_left _ _ _ := Or.inl
  le_sup_right _ _ _ := Or.inr
  sup_le _ _ _ f g p h := h.elim (f p) (g p)
  inf U V p := U p ∧ V p
  inf_le_left _ _ _ := And.left
  inf_le_right _ _ _ := And.right
  le_inf _ _ _ f g p h := ⟨f p h, g p h⟩
  top _ := True
  le_top _ _ _ := trivial
  bot _ := False
  bot_le _ _ := False.elim
  σSup f p := ∃ n, f n p
  le_σSup _ n _ h := ⟨n, h⟩
  σSup_le _ _ f p h := h.elim fun n => f n p
  inf_σSup_le _ _ _ h := h.2.elim fun n k => ⟨n, h.1, k⟩

end Pred

section Necessary
variable {E : Type}

/-- The sets of subsets of `E` generated by "contains `e`". -/
abbrev Contains (E : Type) : Pred (E → Prop) → Prop := Gen fun S => ∃ e, S = fun F => F e

/-- The σ-frame of sets of subsets of `E` generated by "contains `e`". -/
abbrev Subsets (E : Type) : Type := Generated fun S : Pred (E → Prop) => ∃ e, S = fun F => F e

/-- Each generated set of subsets is decided by finitely many elements. -/
theorem Contains.finite {S : Pred (E → Prop)} (h : Contains E S) :
    (∀ F F' : E → Prop, (∀ e, F e → F' e) → S F → S F') ∧
      ∀ F, S F → ∃ l : List E, (∀ e, e ∈ l → F e) ∧ S fun e => e ∈ l := by
  induction h with
  | base h =>
    obtain ⟨e, rfl⟩ := h
    exact ⟨fun _ _ le => le e, fun F he => ⟨[e], fun a ha => List.mem_singleton.mp ha ▸ he,
      List.mem_singleton.mpr rfl⟩⟩
  | top => exact ⟨fun _ _ _ _ => trivial, fun F _ => ⟨[], fun _ h => absurd h List.not_mem_nil,
      trivial⟩⟩
  | bot => exact ⟨fun _ _ _ => id, fun _ h => h.elim⟩
  | inf _ _ ih ih' =>
    refine ⟨fun F F' le h => ⟨ih.1 _ _ le h.1, ih'.1 _ _ le h.2⟩, fun F h => ?_⟩
    obtain ⟨l, hl, k⟩ := ih.2 F h.1
    obtain ⟨l', hl', k'⟩ := ih'.2 F h.2
    exact ⟨l ++ l', fun e he => (List.mem_append.mp he).elim (hl e) (hl' e),
      ih.1 _ _ (fun e he => List.mem_append.mpr (.inl he)) k,
      ih'.1 _ _ (fun e he => List.mem_append.mpr (.inr he)) k'⟩
  | σSup f _ ih =>
    refine ⟨fun F F' le ⟨n, h⟩ => ⟨n, (ih n).1 _ _ le h⟩, fun F ⟨n, h⟩ => ?_⟩
    obtain ⟨l, hl, k⟩ := (ih n).2 F h
    exact ⟨l, hl, n, k⟩

/-- The elements that matter for `S`: adding one can turn a nonmember into a member. -/
def Pivotal (S : Pred (E → Prop)) (e : E) : Prop :=
  ∃ F : E → Prop, ¬ S F ∧ S fun a => F a ∨ a = e

variable (em : ∀ p : Prop, p ∨ ¬ p)
include em

theorem HereditarilyCountable.subset {T R : E → Prop} (h : HereditarilyCountable T)
    (le : ∀ e, R e → T e) : HereditarilyCountable R := by
  induction h generalizing R with
  | empty =>
    have e : R = fun _ => False := funext fun e => propext ⟨le e, False.elim⟩
    rw [e]; exact .empty
  | single a =>
    rcases em (R a) with h | h
    · have e : R = fun e => e = a := funext fun e => propext ⟨le e, fun k => k ▸ h⟩
      rw [e]; exact .single a
    · have e : R = fun _ => False := funext fun e => propext ⟨fun k => h (le e k ▸ k), False.elim⟩
      rw [e]; exact .empty
  | union T _ ih =>
    have e : R = fun e => ∃ n, R e ∧ T n e := funext fun e => propext
      ⟨fun k => (le e k).imp fun _ l => ⟨k, l⟩, fun ⟨_, k, _⟩ => k⟩
    rw [e]; exact .union _ fun n => ih n fun _ k => k.2

/-- **Only hereditarily countably many elements matter for a generated set.** -/
theorem Contains.pivotal {S : Pred (E → Prop)} (h : Contains E S) :
    HereditarilyCountable (Pivotal S) := by
  induction h with
  | base h =>
    obtain ⟨e, rfl⟩ := h
    refine (HereditarilyCountable.single e).subset em fun a ⟨F, no, yes⟩ => ?_
    exact (yes.resolve_left no).symm
  | top => exact HereditarilyCountable.empty.subset em fun _ ⟨_, no, _⟩ => no trivial
  | bot => exact HereditarilyCountable.empty.subset em fun _ ⟨_, _, yes⟩ => yes
  | @inf S S' _ _ ih ih' =>
    refine (HereditarilyCountable.union (fun n e => match n with
      | 0 => Pivotal S e
      | _ + 1 => Pivotal S' e) fun n => by cases n; exacts [ih, ih']).subset em ?_
    rintro e ⟨F, no, yes⟩
    rcases em (S F) with h | h
    · exact ⟨1, F, fun h' => no ⟨h, h'⟩, yes.2⟩
    · exact ⟨0, F, h, yes.1⟩
  | σSup f _ ih =>
    refine (HereditarilyCountable.union _ ih).subset em ?_
    rintro e ⟨F, no, n, yes⟩
    exact ⟨n, F, fun h => no ⟨n, h⟩, yes⟩

/-- A finite set in `S` contains an element that matters, unless the empty set is in `S`. -/
theorem exists_pivotal {S : Pred (E → Prop)} (h : Contains E S) (none : ¬ S fun _ => False)
    (l : List E) (hl : S fun e => e ∈ l) : ∃ e, e ∈ l ∧ Pivotal S e := by
  induction l with
  | nil => exact (none ((Contains.finite h).1 _ _ (fun e he => absurd he List.not_mem_nil) hl)).elim
  | cons a l ih =>
    rcases em (S fun e => e ∈ l) with k | k
    · obtain ⟨e, he, p⟩ := ih k
      exact ⟨e, List.mem_cons_of_mem a he, p⟩
    · exact ⟨a, List.mem_cons_self, _, k, (Contains.finite h).1 _ _ (fun e he =>
        (List.mem_cons.mp he).elim .inr .inl) hl⟩

/-- **Joins in quotients give multiple choice.** -/
theorem multipleChoice_of_imagesClosed (im : ImagesClosed) : CountableMultipleChoice := by
  intro A hA
  -- Restrict sets of subsets of `Σ n, A n` to the subsets that come from subsets of `ℕ`.
  let h : Generated (fun S : Pred ((Σ n, A n) → Prop) => ∃ e, S = fun F => F e) →σ
      Pred (ℕ → Prop) :=
    { toFun := fun S D => S.1 fun e => D e.1
      map_inf' := fun _ _ => rfl
      map_top' := rfl
      map_bot' := rfl
      map_σSup' := fun _ => rfl }
  obtain ⟨⟨S, hS⟩, k⟩ := im _ _ h (fun n D => D n) fun n =>
    (hA n).elim fun a => ⟨⟨fun F => F ⟨n, a⟩, .base ⟨_, rfl⟩⟩, rfl⟩
  have val (D : ℕ → Prop) : S (fun e => D e.1) ↔ ∃ n, D n := iff_of_eq (congrFun k D)
  have none : ¬ S fun _ => False := fun h => ((val fun _ => False).mp h).elim fun _ => id
  refine ⟨Pivotal S, Contains.pivotal em hS, fun n => ?_⟩
  obtain ⟨l, hl, hl'⟩ := (Contains.finite hS).2 _ ((val fun m => m = n).mpr ⟨n, rfl⟩)
  obtain ⟨⟨m, a⟩, he, p⟩ := exists_pivotal em hS none l hl'
  obtain rfl : m = n := hl _ he
  exact ⟨a, p⟩

/-- **The price of joins in quotients.** With excluded middle and unique choice, but no other
form of choice, all quotients have joins of sequences exactly when countable multiple choice
holds. -/
theorem quotientsComplete_iff (uc : UniqueChoice) :
    QuotientsComplete ↔ CountableMultipleChoice :=
  imagesClosed_iff_quotientsComplete.symm.trans
    ⟨multipleChoice_of_imagesClosed em, imagesClosed_of_multipleChoice uc⟩

end Necessary
end Constructive
