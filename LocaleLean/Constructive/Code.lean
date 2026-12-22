/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Constructive.Pick
import LocaleLean.Constructive.ListedZeroOne

/-! # Continuous maps of the space of coins

A `Code` computes each coin of a new sequence from finitely many coins of the old one. It gives a
map of the space of coin sequences (`Code.hom`). Reading the coins in the order given by a rule `σ
: ℕ → ℕ` is an example (`reindex`).

Every such map is proper (`Code.isProper`): an open `V` has a largest open `image V` whose inverse
image is inside `V`, and `image` keeps increasing joins. Therefore every open neighbourhood of the
inverse image of a region `Z` contains the inverse image of a neighbourhood of `Z`
(`IsProper.rel_top`). So if the inverse image of `Z` is null, then `Z` is null for the image of the
law (`IsProper.null`). A zero-one law passes to images in this way (`IsProper.zero_one`).
-/

open SigmaCompleteLattice SigmaSublocale

namespace Constructive
open CoinOpen LowerValuation

/-! ### Finitely many conditions -/

/-- A property that holds from some number on, for each of finitely many things, holds for all of
them from some number on. -/
theorem late_list {α : Type*} {P : α → ℕ → Prop} (l : List α)
    (h : ∀ x ∈ l, ∃ m₀, ∀ m, m₀ ≤ m → P x m) : ∃ m₀, ∀ m, m₀ ≤ m → ∀ x ∈ l, P x m := by
  induction l with
  | nil => exact ⟨0, fun _ _ _ h => absurd h List.not_mem_nil⟩
  | cons x l ih =>
    obtain ⟨m, hm⟩ := h x (.head _)
    obtain ⟨n, hn⟩ := ih fun y hy => h y (.tail _ hy)
    refine ⟨m + n, fun k hk y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hm k (Nat.le_trans (Nat.le_add_right _ _) hk)
    · exact hn k (Nat.le_trans (Nat.le_add_left _ _) hk) y hy

/-! ### Proper maps -/

/-- `r V` is the largest open whose inverse image is inside `V`, the map is closed, and `r` keeps
increasing joins. -/
structure IsProper {X Y : Type*} [SigmaFrame X] [SigmaFrame Y] (e : Y →σ X) (r : X → Y) :
    Prop where
  mono {V W : X} : V ≤ W → r V ≤ r W
  unit (U : Y) : U ≤ r (e U)
  counit (V : X) : e (r V) ≤ V
  inf (V W : X) : r V ⊓ r W ≤ r (V ⊓ W)
  closed (V : X) (U : Y) : r (V ⊔ e U) ≤ r V ⊔ U
  cont (f : ℕ → X) : (∀ n, f n ≤ f (n + 1)) → r (σSup f) ≤ σSup fun n => r (f n)

namespace IsProper
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y] {e : Y →σ X} {r : X → Y}

theorem sup_σSup (h : IsProper e r) (V : X) (s : ℕ → X) :
    r (V ⊔ σSup s) = σSup fun n => r (V ⊔ partialSup s n) := by
  apply le_antisymm
  · refine le_trans (h.mono ?_) (h.cont (fun n => V ⊔ partialSup s n) fun n =>
      sup_le_sup_left le_sup_left V)
    rw [← σSup_partialSup s]
    exact sup_le (le_sup_left.trans (le_σSup (fun n => V ⊔ partialSup s n) 0))
      (σSup_le _ _ fun n => le_sup_right.trans (le_σSup (fun n => V ⊔ partialSup s n) n))
  · refine σSup_le _ _ fun n => h.mono (sup_le_sup_left ?_ V)
    rw [← σSup_partialSup s]
    exact le_σSup _ n

theorem r_top (h : IsProper e r) : r ⊤ = ⊤ :=
  top_le_iff.mp ((h.unit ⊤).trans (h.mono le_top))

theorem r_sup (h : IsProper e r) (V : X) (U : Y) : r (V ⊔ e U) = r V ⊔ U :=
  le_antisymm (h.closed V U)
    (sup_le (h.mono le_sup_left) ((h.unit U).trans (h.mono le_sup_right)))

/-- The opens `a` and `b` are identified if `r` sends them to opens that `Z` identifies, also
after an open that contains `G` is joined to both. With `G = ⊥` this is the inverse image of `Z`.
In general it is the part of the inverse image outside `G`. -/
def outside (h : IsProper e r) (Z : SigmaSublocale Y) (G : X) : SigmaSublocale X where
  rel a b := ∀ V, G ≤ V → Z.rel (r (V ⊔ a)) (r (V ⊔ b))
  equiv := ⟨fun _ _ _ => Z.refl _, fun k V hV => Z.symm (k V hV),
    fun k l V hV => Z.trans (k V hV) (l V hV)⟩
  inf_congr k l V hV := by
    have e (V a b : X) : r (V ⊔ a ⊓ b) = r (V ⊔ a) ⊓ r (V ⊔ b) := by
      rw [sup_inf_left]
      exact le_antisymm (le_inf (h.mono inf_le_left) (h.mono inf_le_right)) (h.inf _ _)
    rw [e, e]
    exact Z.inf_congr (k V hV) (l V hV)
  σSup_congr {s t} k V hV := by
    rw [h.sup_σSup, h.sup_σSup]
    refine Z.σSup_congr fun n => ?_
    induction n generalizing V with
    | zero => exact Z.refl _
    | succ n ihn =>
      have l := ihn (V ⊔ s n) (hV.trans le_sup_left)
      have l' := k n (V ⊔ partialSup t n) (hV.trans le_sup_left)
      rw [sup_right_comm, sup_assoc, sup_right_comm, sup_assoc] at l
      rw [sup_assoc, sup_assoc] at l'
      exact Z.trans l l'

/-- **Neighbourhoods of an inverse image come from neighbourhoods.** -/
theorem rel_top (h : IsProper e r) {Z : SigmaSublocale Y} {V : X}
    (k : pullback e Z ≤ openSub V) : Z ≤ openSub (r V) := by
  have le : h.outside Z ⊥ ≤ pullback e Z := le_pullback_of_forall _ _ _ fun U W k V _ => by
    rw [h.r_sup, h.r_sup]
    exact Z.sup_congr (Z.refl _) k
  have l := le_openSub_iff.mp (le.trans k) ⊥ le_rfl
  rwa [bot_sup_eq, bot_sup_eq, h.r_top, ← le_openSub_iff] at l

variable {μ : LowerValuation X}

/-- **If the inverse image of a region is null, so is the region**, for the image of the law. -/
theorem null (h : IsProper e r) {Z : SigmaSublocale Y} (k : Null μ (pullback e Z)) :
    Null (μ.map e) Z := fun n => by
  obtain ⟨V, le, small⟩ := k n
  exact ⟨r V, h.rel_top le, fun l => small (μ.mono (h.counit V) _ _ l)⟩

end IsProper

theorem LowerValuation.Deficient.pullback {X Y : Type*} [SigmaFrame X] [SigmaFrame Y] {e : Y →σ X}
    {μ : LowerValuation X} {Z : SigmaSublocale Y} (h : Deficient (μ.map e) Z) :
    Deficient μ (SigmaSublocale.pullback e Z) := by
  obtain ⟨U, le, n, k, a, b⟩ := h
  refine ⟨e U, (pullback_mono e le).trans_eq (pullback_openSub e U), n, k, a, ?_⟩
  change (μ (e ⊤)).lt n k at b
  rwa [e.map_top] at b

/-- **A zero-one law passes to the image of the law under a proper map.** -/
theorem IsProper.zero_one {X Y ι : Type*} [SigmaFrame X] [SigmaFrame Y] {e : Y →σ X} {r : X → Y}
    (h : IsProper e r) {μ : LowerValuation X} {a : ι → X →σ X} {b : ι → Y →σ Y}
    (agree : ∀ i, (a i).comp e = e.comp (b i))
    (law : ∀ Z, Stable a Z → Deficient μ Z → Null μ Z) {Z : SigmaSublocale Y} (st : Stable b Z)
    (less : Deficient (μ.map e) Z) : Null (μ.map e) Z := by
  refine h.null (law _ (fun i => ?_) less.pullback)
  rw [← pullback_comp, agree, pullback_comp]
  exact pullback_mono e (st i)

/-! ### Codes -/

/-- A rule that computes each coin of a new sequence from the first coins of the old one. -/
structure Code where
  /-- The new coin at a place, computed from an initial word. -/
  letter : ℕ → List Bool → Bool
  /-- How many old coins are needed. -/
  bound : ℕ → ℕ
  settled (i : ℕ) (v u : List Bool) : bound i ≤ v.length → letter i (v ++ u) = letter i v

namespace Code
variable (c d : Code)

/-- The first `n` new coins. -/
def out : ℕ → List Bool → List Bool
  | 0, _ => []
  | n + 1, v => out n v ++ [c.letter n v]

/-- `T` old coins are enough for the first `n` new coins. -/
def Enough (n T : ℕ) : Prop := ∀ i, i < n → c.bound i ≤ T

/-- A number of old coins that is enough for the first `n` new coins. -/
def need : ℕ → ℕ
  | 0 => 0
  | n + 1 => need n + c.bound n

variable {c d}

theorem Enough.mono {m n S T : ℕ} (h : c.Enough n S) (hn : m ≤ n) (hT : S ≤ T) : c.Enough m T :=
  fun i hi => Nat.le_trans (h i (Nat.lt_of_lt_of_le hi hn)) hT

theorem enough_need (n : ℕ) : c.Enough n (c.need n) := by
  induction n with
  | zero => exact fun i hi => absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    intro i hi
    rcases Nat.lt_or_ge i n with lt | ge
    · exact Nat.le_trans (ih i lt) (Nat.le_add_right _ _)
    · obtain rfl := Nat.le_antisymm (Nat.le_of_lt_succ hi) ge
      exact Nat.le_add_left _ _

theorem length_out (n : ℕ) (v : List Bool) : (c.out n v).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [out, List.length_append, ih]; rfl

theorem out_append {n : ℕ} {v : List Bool} (h : c.Enough n v.length) (u : List Bool) :
    c.out n (v ++ u) = c.out n v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [out, out, ih (h.mono (Nat.le_succ n) (Nat.le_refl _)),
      c.settled n v u (h n (Nat.lt_succ_self n))]

theorem out_add (m k : ℕ) (v : List Bool) : ∃ s, c.out (m + k) v = c.out m v ++ s := by
  induction k with
  | zero => exact ⟨[], (List.append_nil _).symm⟩
  | succ k ih =>
    obtain ⟨s, hs⟩ := ih
    exact ⟨s ++ [c.letter (m + k) v], by rw [← Nat.add_assoc, out, hs, List.append_assoc]⟩

theorem out_take {m n : ℕ} (h : m ≤ n) (v : List Bool) : (c.out n v).take m = c.out m v := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨s, hs⟩ := out_add (c := c) m k v
  rw [hs, List.take_left' (length_out m v)]

theorem mem_out_mono {U : CoinOpen} {m n : ℕ} (le : m ≤ n) {v : List Bool}
    (h : U.mem (c.out m v)) : U.mem (c.out n v) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨s, hs⟩ := out_add (c := c) m k v
  rw [hs]
  exact U.append s h

variable (c) in
/-- The sequences whose new sequence is in `U`. -/
def inverse (U : CoinOpen) : CoinOpen where
  mem v := ∃ m, ∀ u, c.Enough m (v ++ u).length → U.mem (c.out m (v ++ u))
  append w h := h.imp fun m h u hu => by
    rw [List.append_assoc] at hu ⊢
    exact h _ hu
  glue {v} h := by
    obtain ⟨m, hm⟩ := h true
    obtain ⟨n, hn⟩ := h false
    have key : ∀ b u, c.Enough (m + n) (v ++ [b] ++ u).length →
        U.mem (c.out (m + n) (v ++ [b] ++ u)) := fun b u hu => by
      cases b with
      | true =>
        exact mem_out_mono (Nat.le_add_right m n)
          (hm u (hu.mono (Nat.le_add_right m n) (Nat.le_refl _)))
      | false =>
        exact mem_out_mono (Nat.le_add_left n m)
          (hn u (hu.mono (Nat.le_add_left n m) (Nat.le_refl _)))
    refine ⟨m + n, fun u hu => ?_⟩
    cases u with
    | nil =>
      rw [List.append_nil] at hu ⊢
      have k := key true [] (hu.mono (Nat.le_refl _) (by
        rw [List.append_nil, List.length_append]; exact Nat.le_add_right _ _))
      rwa [List.append_nil, out_append hu] at k
    | cons b u =>
      have k := key b u (by rwa [List.append_assoc])
      rwa [List.append_assoc] at k

theorem mem_inverse {U : CoinOpen} {m : ℕ} {v : List Bool} (h : c.Enough m v.length)
    (k : U.mem (c.out m v)) : (c.inverse U).mem v :=
  ⟨m, fun u _ => by rwa [out_append h]⟩

theorem enough_later {m : ℕ} (v : List Bool) {u : List Bool} (h : c.need m ≤ u.length) :
    c.Enough m (v ++ u).length :=
  (enough_need m).mono (Nat.le_refl _) (by
    rw [List.length_append]; exact Nat.le_trans h (Nat.le_add_left _ _))

theorem cover_of_out {A B : List Bool → Prop}
    (le : ∀ m v, c.Enough m v.length → A (c.out m v) → B v) {w : List Bool} (h : Cover A w) :
    ∀ v m, c.Enough m v.length → c.out m v = w → Cover B v := by
  induction h with
  | base h => exact fun v m fit e => .base (le m v fit (by rwa [e]))
  | glue _ ih =>
    intro v m fit e
    refine cover_of_later (c.need (m + 1)) fun u hu => ?_
    refine ih (c.letter m (v ++ u)) (v ++ u) (m + 1) (enough_later v (Nat.le_of_eq hu.symm)) ?_
    rw [out, out_append fit, e]

variable (c) in
/-- The code, as a map of the space of coin sequences. -/
def hom : CoinOpen →σ CoinOpen where
  toFun := c.inverse
  map_inf' U V := by
    apply CoinOpen.ext
    funext v
    refine propext ⟨fun ⟨m, h⟩ => ⟨⟨m, fun u hu => (h u hu).1⟩, ⟨m, fun u hu => (h u hu).2⟩⟩, ?_⟩
    rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    exact ⟨m + n, fun u hu => ⟨mem_out_mono (Nat.le_add_right m n)
      (hm u (hu.mono (Nat.le_add_right m n) (Nat.le_refl _))),
      mem_out_mono (Nat.le_add_left n m)
        (hn u (hu.mono (Nat.le_add_left n m) (Nat.le_refl _)))⟩⟩
  map_top' := CoinOpen.ext <| funext fun _ => propext
    ⟨fun _ => trivial, fun _ => ⟨0, fun _ _ => trivial⟩⟩
  map_bot' := by
    apply CoinOpen.ext
    funext v
    refine propext ⟨fun ⟨m, h⟩ => ?_, False.elim⟩
    exact h (List.replicate (c.need m) true)
      (enough_later v (Nat.le_of_eq List.length_replicate.symm))
  map_σSup' f := by
    apply CoinOpen.ext
    funext v
    refine propext ⟨fun ⟨m, h⟩ => ?_, fun h => ?_⟩
    · refine cover_of_later (c.need m) fun u hu => ?_
      have fit := enough_later (c := c) v (Nat.le_of_eq hu.symm)
      exact cover_of_out (fun m v fit ⟨i, h⟩ => ⟨i, mem_inverse fit h⟩) (h u fit) _ m fit rfl
    · refine Cover.le (U := c.inverse (σSup f)) ?_ h
      rintro w ⟨i, m, h⟩
      exact ⟨m, fun u hu => .base ⟨i, h u hu⟩⟩

/-! ### Comparing codes -/

theorem hom_le_of_eventually
    (h : ∀ i, ∃ T, ∀ v : List Bool, T ≤ v.length → c.letter i v = d.letter i v) (U : CoinOpen) :
    c.hom U ≤ d.hom U := by
  have all (n : ℕ) : ∃ T, ∀ v : List Bool, T ≤ v.length → c.out n v = d.out n v := by
    induction n with
    | zero => exact ⟨0, fun _ _ => rfl⟩
    | succ n ih =>
      obtain ⟨S, hS⟩ := ih
      obtain ⟨T, hT⟩ := h n
      exact ⟨S + T, fun v hv => by
        rw [out, out, hS v (Nat.le_trans (Nat.le_add_right _ _) hv),
          hT v (Nat.le_trans (Nat.le_add_left _ _) hv)]⟩
  rintro v ⟨m, k⟩
  obtain ⟨T, hT⟩ := all m
  refine ⟨m, fun u hu => ?_⟩
  let t := List.replicate (T + c.need m) true
  have ht : t.length = T + c.need m := List.length_replicate
  rw [← out_append hu t, ← hT _ (by
    rw [List.length_append, ht]
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)), List.append_assoc]
  refine k _ ?_
  rw [← List.append_assoc]
  exact enough_later _ (by rw [ht]; exact Nat.le_add_left _ _)

/-- Codes that agree on long words are the same map. -/
theorem hom_congr (h : ∀ i, ∃ T, ∀ v : List Bool, T ≤ v.length → c.letter i v = d.letter i v) :
    c.hom = d.hom := SigmaFrameHom.ext fun U => le_antisymm (hom_le_of_eventually h U)
  (hom_le_of_eventually (fun i => (h i).imp fun _ h v hv => (h v hv).symm) U)

variable (c d) in
/-- First `c`, then `d`. -/
def comp : Code where
  letter i v := d.letter i (c.out (d.bound i) v)
  bound i := c.need (d.bound i)
  settled i v u h := by rw [out_append ((enough_need _).mono (Nat.le_refl _) h)]

theorem out_comp {n N : ℕ} (h : d.Enough n N) (v : List Bool) :
    (c.comp d).out n v = d.out n (c.out N v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [out, out, ih (h.mono (Nat.le_succ n) (Nat.le_refl _))]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (h n (Nat.lt_succ_self n))
    obtain ⟨s, hs⟩ := out_add (c := c) (d.bound n) k v
    rw [hk, hs, d.settled n _ s (Nat.le_of_eq (length_out _ v).symm)]
    rfl

theorem hom_comp (U : CoinOpen) : c.hom (d.hom U) = (c.comp d).hom U := by
  apply le_antisymm
  · rintro v ⟨m, h⟩
    obtain ⟨q, hq⟩ := late_list (P := fun x q => ∀ u, d.Enough q (c.out m (v ++ x) ++ u).length →
        U.mem (d.out q (c.out m (v ++ x) ++ u))) (words (c.need m)) fun x hx => by
      obtain ⟨q, hq⟩ := h x (enough_later v (Nat.le_of_eq (length_of_mem_words hx).symm))
      exact ⟨q, fun k hk u hu => mem_out_mono hk (hq u (hu.mono hk (Nat.le_refl _)))⟩
    refine ⟨q, fun u hu => ?_⟩
    let u' := u ++ List.replicate (c.need m) true
    have hu' : c.need m ≤ u'.length := by
      rw [List.length_append, List.length_replicate]; exact Nat.le_add_left _ _
    have hx : (u'.take (c.need m)).length = c.need m := List.length_take_of_le hu'
    have fit : d.Enough q (m + d.need q) :=
      (enough_need q).mono (Nat.le_refl _) (Nat.le_add_left _ _)
    obtain ⟨s, hs⟩ := out_add (c := c) m (d.need q) (v ++ u')
    have e : c.out m (v ++ u') = c.out m (v ++ u'.take (c.need m)) := by
      conv_lhs => rw [← List.take_append_drop (c.need m) u', ← List.append_assoc]
      exact out_append (enough_later v (Nat.le_of_eq hx.symm)) _
    rw [← out_append hu (List.replicate (c.need m) true), List.append_assoc]
    change U.mem ((c.comp d).out q (v ++ u'))
    have k := hq q (Nat.le_refl q) _ (mem_words hx) s
    rw [← e, ← hs, length_out] at k
    rw [out_comp fit]
    exact k fit
  · rintro v ⟨q, h⟩
    refine ⟨d.need q, fun u hu => mem_inverse (m := q)
      ((enough_need q).mono (Nat.le_refl _) (Nat.le_of_eq (length_out _ _).symm)) ?_⟩
    have k := h (u ++ List.replicate ((c.comp d).need q) true) (by
      rw [← List.append_assoc]
      exact enough_later _ (Nat.le_of_eq List.length_replicate.symm))
    rwa [out_comp (enough_need q), ← List.append_assoc, out_append hu] at k

/-! ### Codes are proper maps -/

theorem out_of_le {n D : ℕ} (h : c.Enough n D) {x : List Bool} (hx : D ≤ x.length) :
    c.out n (x.take D) = c.out n x := by
  conv_rhs => rw [← List.take_append_drop D x]
  exact (out_append (by rwa [List.length_take_of_le hx]) _).symm

variable (c) in
/-- The new words that come only from sequences in `V`. -/
def ImageMem (V : CoinOpen) (w : List Bool) (D : ℕ) : Prop :=
  c.Enough w.length D ∧ ∀ x : List Bool, x.length = D → c.out w.length x = w → V.mem x

theorem ImageMem.mono {V W : CoinOpen} (le : V ≤ W) {w : List Bool} {D : ℕ}
    (h : c.ImageMem V w D) : c.ImageMem W w D := ⟨h.1, fun x hx e => le _ (h.2 x hx e)⟩

theorem ImageMem.raise {V : CoinOpen} {w : List Bool} {D : ℕ} (h : c.ImageMem V w D)
    {x : List Bool} (hx : D ≤ x.length) (e : c.out w.length x = w) : V.mem x := by
  have k := h.2 (x.take D) (List.length_take_of_le hx) (by rwa [out_of_le h.1 hx])
  have k := V.append (x.drop D) k
  rwa [List.take_append_drop] at k

variable (c) in
/-- The largest open whose inverse image is inside `V`. -/
def image (V : CoinOpen) : CoinOpen where
  mem w := ∃ D, c.ImageMem V w D
  append {w} u h := by
    obtain ⟨D, h⟩ := h
    refine ⟨D + c.need (w ++ u).length, (enough_need _).mono (Nat.le_refl _)
      (Nat.le_add_left _ _), fun x hx e => h.raise (by rw [hx]; exact Nat.le_add_right _ _) ?_⟩
    rw [← out_take (c := c) (n := (w ++ u).length) (by
      rw [List.length_append]; exact Nat.le_add_right _ _), e, List.take_left]
  glue {w} h := by
    obtain ⟨D, hD⟩ := h true
    obtain ⟨E, hE⟩ := h false
    have l (b : Bool) : (w ++ [b]).length = w.length + 1 := List.length_append
    refine ⟨D + E, hD.1.mono (by rw [l]; exact Nat.le_succ _) (Nat.le_add_right _ _),
      fun x hx e => ?_⟩
    have k (b : Bool) (hb : c.letter w.length x = b) : c.out (w ++ [b]).length x = w ++ [b] := by
      rw [l, out, e, hb]
    cases hb : c.letter w.length x with
    | true => exact hD.raise (by rw [hx]; exact Nat.le_add_right _ _) (k _ hb)
    | false => exact hE.raise (by rw [hx]; exact Nat.le_add_left _ _) (k _ hb)

theorem mem_of_later {V : CoinOpen} (n : ℕ) {w : List Bool}
    (h : ∀ u : List Bool, u.length = n → V.mem (w ++ u)) : V.mem w :=
  Cover.le (U := V) (fun _ h => h) (cover_of_depth h)

theorem late_σSup {f : ℕ → CoinOpen} (inc : ∀ n, f n ≤ f (n + 1)) {x : List Bool}
    (h : Cover (fun w => ∃ i, (f i).mem w) x) : ∃ n₀, ∀ n, n₀ ≤ n → (f n).mem x := by
  have mono {m n : ℕ} (le : m ≤ n) : f m ≤ f n := by
    induction le with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (inc _)
  induction h with
  | base h => exact h.imp fun i h n hn => mono hn _ h
  | glue _ ih =>
    obtain ⟨m, hm⟩ := ih true
    obtain ⟨n, hn⟩ := ih false
    refine ⟨m + n, fun k hk => (f k).glue fun b => ?_⟩
    cases b with
    | true => exact hm k (Nat.le_trans (Nat.le_add_right _ _) hk)
    | false => exact hn k (Nat.le_trans (Nat.le_add_left _ _) hk)

theorem late_or {V U : CoinOpen} {x : List Bool}
    (h : Cover (fun w => V.mem w ∨ (c.inverse U).mem w) x) : ∃ m₀, ∀ m, m₀ ≤ m → ∀ u,
      c.Enough m (x ++ u).length → V.mem (x ++ u) ∨ U.mem (c.out m (x ++ u)) := by
  induction h with
  | base h =>
    rcases h with h | ⟨m, h⟩
    · exact ⟨0, fun _ _ u _ => .inl (V.append u h)⟩
    · exact ⟨m, fun k hk u hu => .inr (mem_out_mono hk (h u (hu.mono hk (Nat.le_refl _))))⟩
  | @glue x _ ih =>
    obtain ⟨m, hm⟩ := ih true
    obtain ⟨n, hn⟩ := ih false
    refine ⟨m + n, fun k hk u hu => ?_⟩
    have key : ∀ b u, c.Enough k (x ++ [b] ++ u).length →
        V.mem (x ++ [b] ++ u) ∨ U.mem (c.out k (x ++ [b] ++ u)) := fun b u hu => by
      cases b with
      | true => exact hm k (Nat.le_trans (Nat.le_add_right _ _) hk) u hu
      | false => exact hn k (Nat.le_trans (Nat.le_add_left _ _) hk) u hu
    cases u with
    | nil =>
      rw [List.append_nil] at hu ⊢
      have l (b : Bool) : V.mem (x ++ [b]) ∨ U.mem (c.out k x) := by
        have k := key b [] (hu.mono (Nat.le_refl _) (by
          rw [List.append_nil, List.length_append]; exact Nat.le_add_right _ _))
        rwa [List.append_nil, out_append hu] at k
      rcases l true with t | t
      · rcases l false with f | f
        · exact .inl (V.glue fun b => by cases b <;> assumption)
        · exact .inr f
      · exact .inr t
    | cons b u =>
      have k := key b u (by rwa [List.append_assoc])
      rwa [List.append_assoc] at k

theorem forall_or {α : Type*} {P : α → Prop} {Q : Prop} (l : List α) (h : ∀ x ∈ l, P x ∨ Q) :
    (∀ x ∈ l, P x) ∨ Q := by
  induction l with
  | nil => exact .inl fun _ h => absurd h List.not_mem_nil
  | cons a l ih =>
    rcases h a (.head _) with ha | q
    · rcases ih fun x hx => h x (.tail _ hx) with hl | q
      · refine .inl fun x hx => ?_
        rcases List.mem_cons.mp hx with rfl | hx
        exacts [ha, hl x hx]
      · exact .inr q
    · exact .inr q

theorem image_closed (V U : CoinOpen) : c.image (V ⊔ c.hom U) ≤ c.image V ⊔ U := by
  rintro w ⟨D, fit, h⟩
  obtain ⟨m, hm⟩ := late_list (P := fun x m => c.out w.length x = w → ∀ u,
      c.Enough m (x ++ u).length → V.mem (x ++ u) ∨ U.mem (c.out m (x ++ u))) (words D)
    fun x hx => by
      rcases Decidable.em (c.out w.length x = w) with e | ne
      · obtain ⟨m, hm⟩ := late_or (h x (length_of_mem_words hx) e)
        exact ⟨m, fun k hk _ => hm k hk⟩
      · exact ⟨0, fun _ _ e => absurd e ne⟩
  have hm := hm (w.length + m) (Nat.le_add_left _ _)
  refine cover_of_depth (n := m) fun s hs => ?_
  have hy : (w ++ s).length = w.length + m := by rw [List.length_append, hs]
  let T := D + c.need (w.length + m)
  rcases forall_or (P := fun x => c.out (w.length + m) x = w ++ s → V.mem x)
      (Q := U.mem (w ++ s)) (words T) fun x hx => by
    have hx := length_of_mem_words hx
    rcases Decidable.em (c.out (w.length + m) x = w ++ s) with e | ne
    · have le : D ≤ x.length := by rw [hx]; exact Nat.le_add_right _ _
      have ew : c.out w.length x = w := by
        rw [← out_take (Nat.le_add_right w.length m), e, List.take_left]
      have k := hm (x.take D) (mem_words (List.length_take_of_le le))
        (by rwa [out_of_le fit le]) (x.drop D)
      rw [List.take_append_drop, e] at k
      exact (k ((enough_need _).mono (Nat.le_refl _) (by
        rw [hx]; exact Nat.le_add_left _ _))).imp (fun h _ => h) id
    · exact .inl fun e => absurd e ne with all | hU
  · refine .inl ⟨T, (enough_need _).mono (Nat.le_of_eq hy) (Nat.le_add_left _ _), fun x hx e => ?_⟩
    rw [hy] at e
    exact all x (mem_words hx) e
  · exact .inr hU

variable (c) in
/-- **Every code is a proper map.** -/
theorem isProper : IsProper c.hom c.image where
  mono le _ h := h.imp fun _ h => h.mono le
  unit _ w h := ⟨c.need w.length, enough_need _, fun x hx e =>
    mem_inverse (m := w.length) (by rw [hx]; exact enough_need _) (by rwa [e])⟩
  counit V := by
    rintro x ⟨m, h⟩
    refine mem_of_later (c.need m) fun u hu => ?_
    have fit := enough_later (c := c) x (Nat.le_of_eq hu.symm)
    obtain ⟨D, k⟩ := h u fit
    refine mem_of_later D fun t ht => k.raise (by
      rw [List.length_append, ht]; exact Nat.le_add_left _ _) ?_
    rw [length_out, out_append fit]
  inf V W := by
    rintro w ⟨⟨D, h⟩, ⟨E, k⟩⟩
    exact ⟨D + E, h.1.mono (Nat.le_refl _) (Nat.le_add_right _ _), fun x hx e =>
      ⟨h.raise (by rw [hx]; exact Nat.le_add_right _ _) e,
        k.raise (by rw [hx]; exact Nat.le_add_left _ _) e⟩⟩
  closed := image_closed
  cont f inc := by
    rintro w ⟨D, fit, h⟩
    obtain ⟨n, hn⟩ := late_list (P := fun x n => c.out w.length x = w → (f n).mem x) (words D)
      fun x hx => by
        rcases Decidable.em (c.out w.length x = w) with e | ne
        · obtain ⟨n, hn⟩ := late_σSup inc (h x (length_of_mem_words hx) e)
          exact ⟨n, fun k hk _ => hn k hk⟩
        · exact ⟨0, fun _ _ e => absurd e ne⟩
    exact .base ⟨n, D, fit, fun x hx e => hn n (Nat.le_refl n) x (mem_words hx) e⟩

end Code

/-! ### Reading by a rule -/

/-- Read the coins at the places `σ 0, σ 1, …`. -/
def Code.rule (σ : ℕ → ℕ) : Code where
  letter i v := v.getD (σ i) false
  bound i := σ i + 1
  settled _ _ u h := getD_append_left h u

theorem Code.out_rule (σ : ℕ → ℕ) (n : ℕ) (v : List Bool) :
    (Code.rule σ).out n v = pick σ n v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Code.out, ih, pick_add]; rfl

/-- The rule `σ`, as a map of the space of coin sequences: `x` is sent to `x ∘ σ`. -/
def reindex (σ : ℕ → ℕ) : CoinOpen →σ CoinOpen := (Code.rule σ).hom

theorem mem_reindex {σ : ℕ → ℕ} {U : CoinOpen} {v : List Bool} : (reindex σ U).mem v ↔
    ∃ m, ∀ u, Fits σ m (v ++ u).length → U.mem (pick σ m (v ++ u)) :=
  exists_congr fun m => forall_congr' fun u => by rw [Code.out_rule]; exact Iff.rfl

theorem mem_reindex_of_pick {σ : ℕ → ℕ} {U : CoinOpen} {m : ℕ} {v : List Bool}
    (fit : Fits σ m v.length) (h : U.mem (pick σ m v)) : (reindex σ U).mem v :=
  Code.mem_inverse (m := m) fit (by rwa [Code.out_rule])

theorem reindex_comp (σ ρ : ℕ → ℕ) (U : CoinOpen) :
    reindex σ (reindex ρ U) = reindex (fun i => σ (ρ i)) U := by
  refine (Code.hom_comp U).trans (congrArg (· U) (Code.hom_congr fun i => ⟨0, fun v _ => ?_⟩))
  change ((Code.rule σ).out (ρ i + 1) v).getD (ρ i) false = _
  rw [Code.out_rule, getD_pick (Nat.lt_succ_self _)]
  rfl

end Constructive
