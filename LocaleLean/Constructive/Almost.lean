/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Constructive.Code

/-! # Maps that are defined almost everywhere

An `AlmostMap` is a map into `Y` that is defined on the meet of countably many opens `dom i`. For
each precision it agrees with a proper map outside an open of small measure. It has a law
(`AlmostMap.law`), although it is not a map of the whole space.

The inverse image of a region `Z` is an honest sublocale (`AlmostMap.preimage`). It lies inside
every `dom i`. If it is null then `Z` is null (`AlmostMap.null`): outside a small open the map is
proper, and there neighbourhoods of the inverse image come from neighbourhoods of `Z`. So zero-one
laws pass along such maps (`AlmostMap.zero_one`).
-/

open SigmaCompleteLattice SigmaSublocale

namespace Constructive
open LowerValuation

/-! ### Comparing opens part by part -/

section Parts
variable {X : Type*} [SigmaFrame X] {D : SigmaSublocale X} {all : ℕ → X}

theorem rel_all {dom : ℕ → X} (h : ∀ n, D.rel ⊤ (dom n)) (zero : ⊤ ≤ all 0)
    (succ : ∀ n, dom n ⊓ all n ≤ all (n + 1)) (n : ℕ) : D.rel ⊤ (all n) := by
  induction n with
  | zero => rw [top_le_iff.mp zero]; exact D.refl _
  | succ n ih =>
    have k := D.inf_congr (h n) ih
    rw [inf_top_eq] at k
    exact le_openSub_iff.mp ((le_openSub_iff.mpr k).trans (openSub_mono (succ n)))

/-- To show that `A` is inside `B` on a sublocale it is enough to look at countably many parts of
`A`, and at each of them inside some neighbourhood of the sublocale. -/
theorem rel_of_parts (h : ∀ n, D.rel ⊤ (all n)) {A B : X} (P : ℕ → X) (cover : A ≤ σSup P)
    (part : ∀ n, ∃ N, P n ⊓ all N ≤ B) : D.rel (A ⊔ B) B := by
  have part (n : ℕ) : D.rel (P n ⊔ B) B := by
    obtain ⟨N, le⟩ := part n
    have k : D.rel (P n ⊓ ⊤ ⊔ B) (P n ⊓ all N ⊔ B) :=
      D.sup_congr (D.inf_congr (D.refl _) (h N)) (D.refl _)
    rwa [inf_top_eq, sup_eq_right.mpr le] at k
  have k := D.σSup_congr part
  have e : (σSup fun _ : ℕ => B) = B := le_antisymm (σSup_le _ _ fun _ => le_rfl)
    (le_σSup (fun _ : ℕ => B) 0)
  rw [e] at k
  have l := D.inf_congr (D.refl (A ⊔ B)) k
  have le : A ⊔ B ≤ σSup fun n => P n ⊔ B := sup_le
    (cover.trans (σSup_le _ _ fun n => le_sup_left.trans (le_σSup (fun n => P n ⊔ B) n)))
    (le_sup_right.trans (le_σSup (fun n => P n ⊔ B) 0))
  rwa [inf_eq_left.mpr le, inf_eq_right.mpr le_sup_right] at l

theorem rel_of_parts_both (h : ∀ n, D.rel ⊤ (all n)) {A B : X} {P Q : ℕ → X} (hP : A ≤ σSup P)
    (hQ : B ≤ σSup Q) (hPB : ∀ n, ∃ N, P n ⊓ all N ≤ B) (hQA : ∀ n, ∃ N, Q n ⊓ all N ≤ A) :
    D.rel A B := by
  have k := rel_of_parts h Q hQ hQA
  rw [sup_comm] at k
  exact D.trans (D.symm k) (rel_of_parts h P hP hPB)

end Parts

namespace LowerValuation
variable {X : Type*} [SigmaFrame X] {μ : LowerValuation X}

theorem sup_lt {G V : X} {n : ℕ} {k : ℤ} (h : (μ (G ⊔ V)).lt n k) : ∃ m a b,
    (μ G).lt (n + m) a ∧ (μ V).lt (n + m) b ∧ k * 2 ^ m ≤ a + b := by
  refine LowerReal.add_lt.mp ?_
  rw [μ.modular]
  obtain ⟨m, hm⟩ := (μ (G ⊔ V)).round h
  exact ⟨m, _, -1, hm, (μ _).neg _, by omega⟩

theorem lt_of_small {G : X} {n m : ℕ} (h : Small μ n G) {a : ℤ} (k : (μ G).lt (n + m) a) :
    a < 2 ^ m := by
  refine Int.not_le.mp fun le => h (((μ G).lift n m 1).mpr ((μ G).down k ?_))
  rwa [Int.one_mul]

theorem small_sup {G V : X} {n : ℕ} (hG : Small μ (n + 1) G) (hV : Small μ (n + 1) V) :
    Small μ n (G ⊔ V) := fun h => by
  obtain ⟨m, a, b, ha, hb, e⟩ := sup_lt h
  have ha := lt_of_small hG (LowerReal.recast ((μ G).scale.mp ha) (Nat.add_right_comm n m 1) rfl)
  have hb := lt_of_small hV (LowerReal.recast ((μ V).scale.mp hb) (Nat.add_right_comm n m 1) rfl)
  omega

/-- An open that is inside `V` up to arbitrarily small opens has at most the measure of `V`. -/
theorem le_of_almost {U V : X} (h : ∀ s, ∃ G, Small μ s G ∧ U ≤ G ⊔ V) : μ U ≤ μ V := by
  intro n k l
  obtain ⟨m, hm⟩ := (μ U).round l
  obtain ⟨G, small, le⟩ := h (n + m)
  obtain ⟨r, a, b, ha, hb, e⟩ := sup_lt (μ.mono le _ _ hm)
  have ha := lt_of_small small ha
  refine ((μ V).lift n (m + r) k).mpr (LowerReal.recast ((μ V).down hb (j := k * 2 ^ (m + r)) ?_)
    (Nat.add_assoc n m r) rfl)
  rw [mul_two_pow_add]
  rw [Int.add_mul, Int.one_mul] at e
  omega

end LowerValuation

/-- A map that is defined almost everywhere. The open `inv U` holds the points that are known to go
to `U`. -/
structure AlmostMap {X : Type*} [SigmaFrame X] (μ : LowerValuation X) (Y : Type*)
    [SigmaFrame Y] where
  /-- The inverse images of opens. -/
  inv : Y → X
  /-- The map is defined on the meet of these opens. -/
  dom : ℕ → X
  inv_top : inv ⊤ = ⊤
  inv_bot : inv ⊥ = ⊥
  mono {U V : Y} : U ≤ V → inv U ≤ inv V
  inv_inf (U V : Y) : inv U ⊓ inv V ≤ inv (U ⊓ V)
  approx (s : ℕ) : ∃ (G : X) (e : Y →σ X) (r : X → Y), Small μ s G ∧ IsProper e r ∧
    (∀ i, G ⊔ dom i = ⊤) ∧ ∀ U, G ⊔ inv U = G ⊔ e U

namespace AlmostMap
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y] {μ : LowerValuation X} (f : AlmostMap μ Y)

/-- The image of the law. -/
def law : LowerValuation Y where
  toFun U := μ (f.inv U)
  map_bot' := by rw [f.inv_bot]; exact μ.map_bot'
  mono' h := μ.mono (f.mono h)
  modular' U V := by
    have e : f.inv U ⊓ f.inv V = f.inv (U ⊓ V) :=
      le_antisymm (f.inv_inf U V) (le_inf (f.mono inf_le_left) (f.mono inf_le_right))
    rw [μ.modular, e]
    congr 1
    refine le_antisymm (μ.mono (sup_le (f.mono le_sup_left) (f.mono le_sup_right))) ?_
    refine le_of_almost fun s => ?_
    obtain ⟨G, e, r, small, _, _, agree⟩ := f.approx s
    refine ⟨G, small, le_sup_right.trans ((agree _).le.trans (sup_le le_sup_left ?_))⟩
    rw [e.map_sup]
    refine sup_le ?_ ?_
    · exact le_sup_right.trans ((agree U).ge.trans (sup_le_sup_left le_sup_left G))
    · exact le_sup_right.trans ((agree V).ge.trans (sup_le_sup_left le_sup_right G))
  cont' g inc n k l := by
    refine μ.cont' (fun i => f.inv (g i)) (fun i => f.mono (inc i)) n k
      (le_of_almost (V := σSup fun i => f.inv (g i)) (fun s => ?_) n k l)
    obtain ⟨G, e, r, small, _, _, agree⟩ := f.approx s
    refine ⟨G, small, le_sup_right.trans ((agree _).le.trans (sup_le le_sup_left ?_))⟩
    rw [e.map_σSup]
    exact σSup_le _ _ fun i => le_sup_right.trans ((agree (g i)).ge.trans
      (sup_le_sup_left (le_σSup (fun i => f.inv (g i)) i) G))

/-- The congruence generated by the domain and by the pairs that `Z` identifies. -/
inductive PreRel (Z : SigmaSublocale Y) : X → X → Prop
  | dom (i : ℕ) : PreRel Z ⊤ (f.dom i)
  | base {U V : Y} : Z.rel U V → PreRel Z (f.inv U) (f.inv V)
  | refl (a : X) : PreRel Z a a
  | symm {a b : X} : PreRel Z a b → PreRel Z b a
  | trans {a b c : X} : PreRel Z a b → PreRel Z b c → PreRel Z a c
  | inf_congr {a a' b b' : X} : PreRel Z a a' → PreRel Z b b' → PreRel Z (a ⊓ b) (a' ⊓ b')
  | σSup_congr {s t : ℕ → X} : (∀ i, PreRel Z (s i) (t i)) → PreRel Z (σSup s) (σSup t)

/-- The inverse image of a region. -/
def preimage (Z : SigmaSublocale Y) : SigmaSublocale X where
  rel := PreRel f Z
  equiv := ⟨.refl, .symm, .trans⟩
  inf_congr := .inf_congr
  σSup_congr := .σSup_congr

/-- The part of the space where the map is defined. -/
def domain : SigmaSublocale X := f.preimage ⊤

variable {f}

theorem rel_dom (i : ℕ) : f.domain.rel ⊤ (f.dom i) := PreRel.dom i

theorem le_preimage {C : SigmaSublocale X} {Z : SigmaSublocale Y} (dom : ∀ i, C.rel ⊤ (f.dom i))
    (base : ∀ U V, Z.rel U V → C.rel (f.inv U) (f.inv V)) : C ≤ f.preimage Z := by
  intro a b h
  induction h with
  | dom i => exact dom i
  | base h => exact base _ _ h
  | refl => exact C.refl _
  | symm _ ih => exact C.symm ih
  | trans _ _ ih ih' => exact C.trans ih ih'
  | inf_congr _ _ ih ih' => exact C.inf_congr ih ih'
  | σSup_congr _ ih => exact C.σSup_congr ih

theorem preimage_le_domain (Z : SigmaSublocale Y) : f.preimage Z ≤ f.domain :=
  le_preimage .dom fun _ _ h => .base ((le_top : Z ≤ ⊤) _ _ h)

/-- **If the inverse image of a region is null, so is the region.** -/
theorem null {Z : SigmaSublocale Y} (h : Null μ (f.preimage Z)) : Null f.law Z := fun n => by
  obtain ⟨V, le, small⟩ := h (n + 1)
  obtain ⟨G, e, r, smallG, proper, dom, agree⟩ := f.approx (n + 1)
  have out : proper.outside Z G ≤ f.preimage Z := by
    refine le_preimage (fun i W hW => ?_) fun U U' h W hW => ?_
    · rw [show W ⊔ f.dom i = ⊤ from top_le_iff.mp ((dom i).ge.trans (sup_le_sup_right hW _)),
        sup_top_eq]
      exact Z.refl _
    · have k (U : Y) : W ⊔ f.inv U = W ⊔ e U := by
        rw [← sup_eq_left.mpr hW, sup_assoc, agree, sup_assoc]
      rw [k, k, proper.r_sup, proper.r_sup]
      exact Z.sup_congr (Z.refl _) h
  have k := le_openSub_iff.mp (out.trans le) G le_rfl
  rw [sup_top_eq, proper.r_top] at k
  refine ⟨r (G ⊔ V), le_openSub_iff.mpr k, fun l => small_sup smallG small (μ.mono ?_ _ _ l)⟩
  exact le_sup_right.trans ((agree _).le.trans (sup_le le_sup_left (proper.counit _)))

theorem deficient {Z : SigmaSublocale Y} (h : Deficient f.law Z) :
    Deficient μ (f.preimage Z) := by
  obtain ⟨U, le, n, k, a, b⟩ := h
  refine ⟨f.inv U, le_openSub_iff.mpr ?_, n, k, a, ?_⟩
  · have k : (f.preimage Z).rel (f.inv ⊤) (f.inv U) := .base (le_openSub_iff.mp le)
    rwa [f.inv_top] at k
  · change (μ (f.inv ⊤)).lt n k at b
    rwa [f.inv_top] at b

/-- **A zero-one law passes to the image of the law under a map that is defined almost everywhere.**
The maps have to agree only on the domain. -/
theorem zero_one {ι : Type*} {a : ι → X →σ X} {b : ι → Y →σ Y}
    (dom : ∀ i j, f.domain.rel ⊤ (a i (f.dom j)))
    (agree : ∀ i U, f.domain.rel (a i (f.inv U)) (f.inv (b i U)))
    (law : ∀ Z, Stable a Z → Deficient μ Z → Null μ Z) {Z : SigmaSublocale Y} (st : Stable b Z)
    (less : Deficient f.law Z) : Null f.law Z := by
  refine null (law _ (fun i => ?_) (deficient less))
  have sub := preimage_le_domain (f := f) Z
  refine le_pullback_of_forall _ _ _ fun U V h => ?_
  induction h with
  | dom j => rw [(a i).map_top]; exact sub _ _ (dom i j)
  | base h =>
    exact PreRel.trans (sub _ _ (agree i _)) (PreRel.trans
      (.base (st i _ _ (pullback_of_rel (b i) h))) (PreRel.symm (sub _ _ (agree i _))))
  | refl => exact .refl _
  | symm _ ih => exact PreRel.symm ih
  | trans _ _ ih ih' => exact PreRel.trans ih ih'
  | inf_congr _ _ ih ih' => rw [(a i).map_inf, (a i).map_inf]; exact PreRel.inf_congr ih ih'
  | σSup_congr _ ih => rw [(a i).map_σSup, (a i).map_σSup]; exact PreRel.σSup_congr ih

end AlmostMap
end Constructive
