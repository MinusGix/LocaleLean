/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.SigmaFrame.PresentedRel
import Mathlib.Data.Rat.Encodable
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Tactic.Linarith

/-!
# The pointfree frame of reals 𝔏(ℝ)

The **frame of reals** `𝔏ℝ` (Banaschewski–Mulvey, Picado–Pultr §XIV.1.1) is the
σ-frame presented by generators `(p, q) ∈ ℚ × ℚ` — thought of as formal open
intervals — subject to the four canonical relations:

* (R1) `(p, q) ⊓ (r, s) = (max p r, min q s)`
* (R2) `(p, q) ⊔ (r, s) = (p, s)` whenever `p ≤ r < q ≤ s`
* (R3) `(p, q) = ⋁σ { (r, s) | p < r < s < q }` — interpolation
* (R4) `⊤ = ⋁σ { (p, q) | p, q ∈ ℚ }` — intervals exhaust

All pairs `(p, q) ∈ ℚ × ℚ` are generators; when `p ≥ q` the interpolation set in
(R3) is empty and the relation forces `(p, q) = ⊥`.

𝔏(ℝ) is the canonical non-spatial-but-useful locale; its points (σ-frame homs
`𝔏ℝ →σ {⊥, ⊤}`) are Dedekind cuts. No Lean formalization of it exists.

## Main definitions

* `RealGen` — the type `ℚ × ℚ` of formal-interval generators
* `Reals.relation` — the four-relation family as an inductive σ-frame-expression
  relation on `FreeσFrame RealGen`
* `Reals` — 𝔏(ℝ), the σ-frame presented by `RealGen` and `relation`
* `Reals.gen p q` — the generator `(p, q)` as an element of `Reals`

## References

* Banaschewski–Mulvey, *Stone-Čech compactification of locales II*, p. 108.
* Picado–Pultr, *Frames and Locales* §XIV.1.1, pp. 269–270.
-/

universe u

/-- Generators of 𝔏(ℝ): unrestricted pairs `(p, q) ∈ ℚ × ℚ` representing formal
open intervals. When `p ≥ q` the interpolation relation (R3) forces the
corresponding generator to `⊥`, so no subtype restriction is needed. -/
abbrev RealGen : Type := ℚ × ℚ

namespace Reals

/-- Shorthand: the free-σ-frame element corresponding to the formal interval
`(p, q)`. -/
noncomputable def formalInterval (p q : ℚ) : FreeσFrame RealGen :=
  FreeσFrame.unit (p, q)

/-- The four defining relations of the Banaschewski–Mulvey frame of reals. -/
inductive relation : FreeσFrame RealGen → FreeσFrame RealGen → Prop
  /-- (R1) `(p, q) ⊓ (r, s) = (max p r, min q s)`. -/
  | R1 (p q r s : ℚ) :
      relation (formalInterval p q ⊓ formalInterval r s)
               (formalInterval (max p r) (min q s))
  /-- (R2) `(p, q) ⊔ (r, s) = (p, s)` when `p ≤ r < q ≤ s`. -/
  | R2 (p q r s : ℚ) (h₁ : p ≤ r) (h₂ : r < q) (h₃ : q ≤ s) :
      relation (formalInterval p q ⊔ formalInterval r s)
               (formalInterval p s)
  /-- (R3) `(p, q) = ⋁σ { (r, s) | p < r < s < q }`. -/
  | R3 (p q : ℚ) :
      relation (formalInterval p q)
               (SigmaCompleteLattice.σiSup (fun (b : RealGen) =>
                 if p < b.1 ∧ b.1 < b.2 ∧ b.2 < q then FreeσFrame.unit b else ⊥))
  /-- (R4) `⊤ = ⋁σ { (p, q) | p, q ∈ ℚ }`. -/
  | R4 :
      relation ⊤ (SigmaCompleteLattice.σiSup
        (fun (pq : RealGen) => FreeσFrame.unit pq))

end Reals

/-- The pointfree frame of reals — the σ-frame presented by generators
`RealGen` modulo the four Banaschewski–Mulvey relations. -/
def Reals : Type := PresentedRel RealGen Reals.relation

/-- Notation for the frame of reals. -/
scoped[Reals] notation "𝔏ℝ" => Reals

namespace Reals

noncomputable instance : SigmaFrame Reals :=
  inferInstanceAs (SigmaFrame (PresentedRel RealGen relation))

/-- The generator `(p, q)` as an element of `Reals`. -/
noncomputable def gen (p q : ℚ) : Reals := PresentedRel.unit (p, q)

@[simp] theorem gen_eq_unit (p q : ℚ) :
    gen p q = PresentedRel.unit (R := relation) (p, q) := rfl

/-! ### R1: formal meet -/

theorem gen_inf_gen (p q r s : ℚ) :
    gen p q ⊓ gen r s = gen (max p r) (min q s) := by
  change (PresentedRel.quot (formalInterval p q) ⊓
      PresentedRel.quot (formalInterval r s) : Reals) =
    PresentedRel.quot (formalInterval (max p r) (min q s))
  rw [show (PresentedRel.quot (formalInterval p q) ⊓
      PresentedRel.quot (formalInterval r s) : Reals) =
      PresentedRel.quot (formalInterval p q ⊓ formalInterval r s) from rfl]
  exact PresentedRel.quot_eq_of_R (relation.R1 p q r s)

/-- Subset monotonicity: shrinking the interval gives a smaller element.
`(p', q') ⊆ (p, q)` as rational pairs implies `gen p' q' ≤ gen p q` in `Reals`. -/
theorem gen_le_gen {p p' q q' : ℚ} (hp : p ≤ p') (hq : q' ≤ q) :
    gen p' q' ≤ gen p q := by
  have hmeet : gen p q ⊓ gen p' q' = gen p' q' := by
    rw [gen_inf_gen]
    congr 1
    · exact max_eq_right hp
    · exact min_eq_right hq
  exact hmeet.symm.le.trans inf_le_left

/-! ### R2: overlap union -/

theorem gen_sup_gen {p q r s : ℚ} (h₁ : p ≤ r) (h₂ : r < q) (h₃ : q ≤ s) :
    gen p q ⊔ gen r s = gen p s := by
  change (PresentedRel.quot (formalInterval p q) ⊔
      PresentedRel.quot (formalInterval r s) : Reals) =
    PresentedRel.quot (formalInterval p s)
  rw [show (PresentedRel.quot (formalInterval p q) ⊔
      PresentedRel.quot (formalInterval r s) : Reals) =
      PresentedRel.quot (formalInterval p q ⊔ formalInterval r s) from rfl]
  exact PresentedRel.quot_eq_of_R (relation.R2 p q r s h₁ h₂ h₃)

/-- Decomposition of `gen a₀ a_{N+2}` as a finite sup of overlapping doublets
`gen aₖ a_{k+2}` for a strictly monotone chain `a : ℕ → ℚ`. Used in both
`Reals/Add.lean` and `Reals/Mul.lean` for the R2 rectangle-subdivision
arguments. -/
lemma gen_chain_sup (a : ℕ → ℚ) (hmono : StrictMono a) (N : ℕ) :
    (Finset.range (N + 1)).sup (fun k : ℕ => gen (a k) (a (k + 2))) =
      gen (a 0) (a (N + 2)) := by
  induction N with
  | zero =>
    change (Finset.range 1).sup (fun k : ℕ => gen (a k) (a (k + 2))) = gen (a 0) (a 2)
    rw [Finset.range_one]
    simp
  | succ N ih =>
    rw [show N + 1 + 1 = (N + 1) + 1 from rfl, Finset.range_add_one, Finset.sup_insert, ih]
    rw [sup_comm]
    exact gen_sup_gen
      (hmono.monotone (Nat.zero_le _))
      (hmono (Nat.lt_succ_self _))
      (hmono.monotone (Nat.le_succ _))

/-! ### R3: interpolation -/

theorem gen_eq_σiSup_interp (p q : ℚ) :
    gen p q = SigmaCompleteLattice.σiSup (fun (b : RealGen) =>
      if p < b.1 ∧ b.1 < b.2 ∧ b.2 < q then PresentedRel.unit (R := relation) b
      else (⊥ : Reals)) := by
  change (PresentedRel.quot (formalInterval p q) : Reals) = _
  have hRHS : (SigmaCompleteLattice.σiSup (fun (b : RealGen) =>
        if p < b.1 ∧ b.1 < b.2 ∧ b.2 < q then PresentedRel.unit (R := relation) b
        else (⊥ : Reals))) =
      PresentedRel.quot
        (SigmaCompleteLattice.σiSup (fun (b : RealGen) =>
          if p < b.1 ∧ b.1 < b.2 ∧ b.2 < q then FreeσFrame.unit b
          else (⊥ : FreeσFrame RealGen))) := by
    change _ = PresentedRel.quotHom (R := relation)
      (SigmaCompleteLattice.σiSup (fun (b : RealGen) =>
        if p < b.1 ∧ b.1 < b.2 ∧ b.2 < q then FreeσFrame.unit b
        else (⊥ : FreeσFrame RealGen)))
    unfold SigmaCompleteLattice.σiSup
    rw [SigmaFrameHomClass.map_σSup]
    congr 1
    ext n
    rcases Encodable.decode (α := RealGen) n with _ | b
    · simp
    · by_cases hb : p < b.1 ∧ b.1 < b.2 ∧ b.2 < q
      · simp [hb]; rfl
      · simp [hb]
  rw [hRHS]
  exact PresentedRel.quot_eq_of_R (relation.R3 p q)

/-! ### R4: intervals exhaust -/

theorem top_eq_σiSup_gen :
    (⊤ : Reals) = SigmaCompleteLattice.σiSup
      (fun (pq : RealGen) => PresentedRel.unit (R := relation) pq) := by
  have hRHS : (SigmaCompleteLattice.σiSup
        (fun (pq : RealGen) => PresentedRel.unit (R := relation) pq) : Reals) =
      PresentedRel.quot
        (SigmaCompleteLattice.σiSup (fun (pq : RealGen) => FreeσFrame.unit pq)) := by
    change _ = PresentedRel.quotHom (R := relation)
        (SigmaCompleteLattice.σiSup (fun (pq : RealGen) => FreeσFrame.unit pq))
    unfold SigmaCompleteLattice.σiSup
    rw [SigmaFrameHomClass.map_σSup]
    congr 1
    ext n
    rcases Encodable.decode (α := RealGen) n with _ | pq
    · simp
    · rfl
  rw [hRHS]
  change (PresentedRel.quot (⊤ : FreeσFrame RealGen) : Reals) = _
  exact PresentedRel.quot_eq_of_R relation.R4

/-! ### Corollary of R3: degenerate pairs are ⊥ -/

/-- When `p ≥ q`, the interpolation set `{(r, s) | p < r < s < q}` is empty, so
`(p, q) = ⊥` in `𝔏ℝ`. -/
theorem gen_eq_bot_of_ge {p q : ℚ} (h : q ≤ p) : gen p q = (⊥ : Reals) := by
  rw [gen_eq_σiSup_interp]
  apply le_antisymm
  · apply SigmaCompleteLattice.σiSup_le
    intro b
    by_cases hb : p < b.1 ∧ b.1 < b.2 ∧ b.2 < q
    · exfalso
      obtain ⟨h1, h2, h3⟩ := hb
      linarith
    · simp [hb]
  · exact bot_le

/-! ### Universal property

A σ-frame hom `𝔏ℝ →σ M` is the same data as a function `f : ℚ × ℚ → M`
whose free-σ-frame lift respects the four relations `R1–R4`. -/

variable {M : Type*} [SigmaFrame M]

/-- Lift a function `f : ℚ × ℚ → M` to a σ-frame hom `𝔏ℝ →σ M`, given it
respects the four B–M relations after extension along `FreeσFrame.lift`. -/
noncomputable def lift (f : RealGen → M)
    (h : ∀ {x y}, relation x y →
      FreeσFrame.lift f x = FreeσFrame.lift f y) :
    Reals →σ M :=
  PresentedRel.lift f h

@[simp] theorem lift_gen (f : RealGen → M)
    (h : ∀ {x y}, relation x y →
      FreeσFrame.lift f x = FreeσFrame.lift f y) (p q : ℚ) :
    lift f h (gen p q) = f (p, q) :=
  PresentedRel.lift_unit f h (p, q)

theorem lift_unique (f : RealGen → M)
    (h : ∀ {x y}, relation x y →
      FreeσFrame.lift f x = FreeσFrame.lift f y)
    (ψ : Reals →σ M) (hψ : ∀ p q, ψ (gen p q) = f (p, q)) :
    ψ = lift f h :=
  PresentedRel.lift_unique f h ψ (fun pq => hψ pq.1 pq.2)

/-- **Extensionality on generators**: two σ-frame homs `Reals →σ M` agreeing
on every `gen p q` are equal. Proved via `lift_unique`: each is the unique
lift of the common generator-values function. -/
theorem hom_ext {ψ φ : Reals →σ M}
    (h : ∀ p q, ψ (gen p q) = φ (gen p q)) : ψ = φ := by
  have hresp : ∀ {x y : FreeσFrame RealGen}, Reals.relation x y →
      FreeσFrame.lift (M := M) (fun pq : RealGen => ψ (gen pq.1 pq.2)) x =
      FreeσFrame.lift (M := M) (fun pq : RealGen => ψ (gen pq.1 pq.2)) y := by
    have hlift :
        FreeσFrame.lift (M := M) (fun pq : RealGen => ψ (gen pq.1 pq.2)) =
          ψ.comp PresentedRel.quotHom := by
      symm
      apply FreeσFrame.lift_unique
      intro pq
      change ψ (PresentedRel.quotHom (FreeσFrame.unit pq)) = ψ (gen pq.1 pq.2)
      rw [PresentedRel.quotHom_unit]; rfl
    intro x y hxy
    rw [hlift]
    change ψ (PresentedRel.quotHom x) = ψ (PresentedRel.quotHom y)
    have heq : (PresentedRel.quotHom x : Reals) = PresentedRel.quotHom y := by
      change PresentedRel.quot x = PresentedRel.quot y
      exact PresentedRel.quot_eq_of_R hxy
    rw [heq]
  have eq1 : ψ = Reals.lift _ hresp :=
    Reals.lift_unique _ hresp ψ (fun _ _ => rfl)
  have eq2 : φ = Reals.lift _ hresp := by
    apply Reals.lift_unique
    intro p q
    exact (h p q).symm
  rw [eq1, eq2]

/-! ### Basis decompositions

Two forms, of increasing strength. The "weak" form follows directly from R4 +
σ-distributivity. The "strong" form requires structural argument through the
quotient. -/

/-- **Weak basis decomposition**: every element of `Reals` is the σSup of its
pointwise intersections with the rational-interval generators. -/
theorem eq_σiSup_inf_gen (a : Reals) :
    a = SigmaCompleteLattice.σiSup (fun pq : RealGen => gen pq.1 pq.2 ⊓ a) := by
  calc a = a ⊓ ⊤ := (inf_top_eq a).symm
    _ = a ⊓ SigmaCompleteLattice.σiSup
          (fun pq : RealGen => PresentedRel.unit (R := relation) pq) := by
      rw [← top_eq_σiSup_gen]
    _ = SigmaCompleteLattice.σiSup
          (fun pq : RealGen => a ⊓ PresentedRel.unit (R := relation) pq) := by
      rw [SigmaCompleteLattice.inf_σiSup_eq]
    _ = SigmaCompleteLattice.σiSup (fun pq : RealGen => gen pq.1 pq.2 ⊓ a) := by
      congr 1; ext pq; rw [inf_comm]; rfl

/-- Helper: a finite meet of rational-interval generators compacts (via R1) to
`⊤` (empty meet), `⊥` (disjoint endpoints), or a single generator `gen p q`
with `p < q`. -/
theorem finset_inf_gens_form (t : Finset RealGen) :
    t.inf (fun pq : RealGen => gen pq.1 pq.2) = ⊤ ∨
    t.inf (fun pq : RealGen => gen pq.1 pq.2) = (⊥ : Reals) ∨
    ∃ p q : ℚ, p < q ∧
      t.inf (fun pq : RealGen => gen pq.1 pq.2) = gen p q := by
  induction t using Finset.induction_on with
  | empty => left; exact Finset.inf_empty
  | insert pq₀ t' _ ih =>
    rw [Finset.inf_insert]
    rcases ih with h | h | ⟨p', q', hp'q', heq⟩
    · rw [h, inf_top_eq]
      by_cases hdeg : pq₀.2 ≤ pq₀.1
      · right; left; exact gen_eq_bot_of_ge hdeg
      · push_neg at hdeg
        right; right; exact ⟨pq₀.1, pq₀.2, hdeg, rfl⟩
    · rw [h, inf_bot_eq]; right; left; rfl
    · rw [heq, gen_inf_gen]
      by_cases hdeg : min pq₀.2 q' ≤ max pq₀.1 p'
      · right; left; exact gen_eq_bot_of_ge hdeg
      · push_neg at hdeg
        right; right
        exact ⟨max pq₀.1 p', min pq₀.2 q', hdeg, rfl⟩

open Classical in
/-- **Strong basis decomposition**: every element of `Reals` is the σSup of the
generators `gen p q` that are `≤ a`. This makes `Reals` a "basis-generated"
σ-frame where the basis is `{gen pq : RealGen}`. -/
theorem eq_σiSup_gen_le (a : Reals) :
    a = SigmaCompleteLattice.σiSup (fun pq : RealGen =>
      if gen pq.1 pq.2 ≤ a then gen pq.1 pq.2 else (⊥ : Reals)) := by
  refine le_antisymm ?_ ?_
  · -- a ≤ σiSup: reduce to FreeσFrame representative via Quotient.ind.
    induction a using SigmaSublocale.Quotient.ind with
    | _ A =>
      obtain ⟨f, hf_form, hfsup⟩ := DownSetSigma.exists_eq_σSup_principal_or_bot A
      -- quotHom = FreeσFrame.lift (gen on generators), since both σ-frame homs
      -- agree on unit pq (both give gen pq.1 pq.2).
      have hquot_lift : (PresentedRel.quotHom : FreeσFrame RealGen →σ Reals) =
          FreeσFrame.lift (fun pq : RealGen => gen pq.1 pq.2) := by
        apply FreeσFrame.lift_unique
        intro pq; rfl
      set a := (SigmaSublocale.Quotient.mk _ A : Reals) with ha_def
      have ha_eq : a = SigmaCompleteLattice.σSup
          (fun n => PresentedRel.quotHom (f n)) := by
        show PresentedRel.quotHom A = _
        rw [hfsup, SigmaFrameHom.map_σSup]
      conv_lhs => rw [ha_eq]
      apply SigmaCompleteLattice.σSup_le
      intro n
      rcases hf_form n with hbot | ⟨s, hprinc⟩
      · rw [hbot, SigmaFrameHom.map_bot]; exact bot_le
      · rw [hprinc, hquot_lift]
        -- lift (...) (principal s) = finsetHom (...) s = (s.ofDual).inf gens
        show (DownSetSigma.liftHom (FreeσFrame.finsetHom
          (fun pq : RealGen => gen pq.1 pq.2))) (DownSetSigma.principal s) ≤ _
        rw [DownSetSigma.liftHom_principal]
        show (OrderDual.ofDual s).inf (fun pq : RealGen => gen pq.1 pq.2) ≤ _
        set t := OrderDual.ofDual s
        -- t.inf gens ≤ a (from σSup decomposition)
        have hle_a : t.inf (fun pq : RealGen => gen pq.1 pq.2) ≤ a := by
          have hstep : PresentedRel.quotHom (f n) ≤ a := by
            rw [ha_eq]
            exact SigmaCompleteLattice.le_σSup
              (fun n => PresentedRel.quotHom (f n)) n
          rw [hprinc, hquot_lift] at hstep
          show (OrderDual.ofDual s).inf (fun pq : RealGen => gen pq.1 pq.2) ≤ a
          calc (OrderDual.ofDual s).inf (fun pq : RealGen => gen pq.1 pq.2)
              = (DownSetSigma.liftHom (FreeσFrame.finsetHom
                  (fun pq : RealGen => gen pq.1 pq.2))) (DownSetSigma.principal s) := by
                rw [DownSetSigma.liftHom_principal]; rfl
            _ ≤ a := hstep
        rcases finset_inf_gens_form t with ht | ht | ⟨p, q, hpq, ht⟩
        · -- Empty / full case: t.inf = ⊤, so a = ⊤, approx a = ⊤.
          rw [ht]
          have ha_top : a = ⊤ := top_le_iff.mp (ht ▸ hle_a)
          -- Show: ⊤ ≤ σiSup (fun pq => if gen pq ≤ a then gen pq else ⊥)
          -- First show approx a = ⊤ (via R4), then ⊤ ≤ ⊤.
          suffices h_top : SigmaCompleteLattice.σiSup (fun pq : RealGen =>
              if gen pq.1 pq.2 ≤ a then gen pq.1 pq.2 else (⊥ : Reals)) = ⊤ by
            rw [h_top]
          apply le_antisymm le_top
          rw [top_eq_σiSup_gen]
          apply SigmaCompleteLattice.σiSup_le
          intro pq
          have hpq_le_a : gen pq.1 pq.2 ≤ a := ha_top ▸ le_top
          change gen pq.1 pq.2 ≤ _
          calc gen pq.1 pq.2
              = (if gen pq.1 pq.2 ≤ a then gen pq.1 pq.2 else (⊥ : Reals)) :=
                (if_pos hpq_le_a).symm
            _ ≤ _ := SigmaCompleteLattice.le_σiSup
              (fun pq : RealGen =>
                if gen pq.1 pq.2 ≤ a then gen pq.1 pq.2 else (⊥ : Reals)) pq
        · rw [ht]; exact bot_le
        · rw [ht]
          have hgen_le_a : gen p q ≤ a := ht ▸ hle_a
          calc gen p q = (if gen p q ≤ a then gen p q else (⊥ : Reals)) := by
                rw [if_pos hgen_le_a]
            _ ≤ _ := SigmaCompleteLattice.le_σiSup
              (fun pq : RealGen => if gen pq.1 pq.2 ≤ a
                then gen pq.1 pq.2 else (⊥ : Reals)) (p, q)
  · -- σiSup ≤ a: each term is ⊥ or gen pq with gen pq ≤ a.
    apply SigmaCompleteLattice.σiSup_le
    intro pq
    split_ifs with h
    · exact h
    · exact bot_le

/-- **Pointwise inequality from generators**: two σ-frame homs `Reals →σ M`
satisfy `ψ ≤ φ` iff `ψ (gen p q) ≤ φ (gen p q)` for every rational pair. The
forward direction is trivial; the reverse uses the strong basis decomposition
to expand each `a : Reals` into a σiSup over generators below `a`. -/
theorem hom_le_of_gen {ψ φ : Reals →σ M}
    (h : ∀ p q, ψ (gen p q) ≤ φ (gen p q)) : ψ ≤ φ := by
  intro a
  classical
  show ψ a ≤ φ a
  conv_lhs => rw [eq_σiSup_gen_le a]
  rw [SigmaFrameHom.map_σiSup]
  apply SigmaCompleteLattice.σiSup_le
  intro pq
  by_cases hgen : gen pq.1 pq.2 ≤ a
  · rw [if_pos hgen]
    refine (h pq.1 pq.2).trans ?_
    -- `gen pq.1 pq.2 ≤ a`, so `gen pq.1 pq.2 = φ⁻¹ (φ (gen pq.1 pq.2))` and the
    -- σiSup containing `φ (gen pq.1 pq.2)` is bounded below by `φ (gen pq.1 pq.2)`.
    conv_rhs => rw [eq_σiSup_gen_le a, SigmaFrameHom.map_σiSup]
    have hle := SigmaCompleteLattice.le_σiSup
      (fun pq' : RealGen => φ (if gen pq'.1 pq'.2 ≤ a then gen pq'.1 pq'.2
        else (⊥ : Reals))) pq
    refine le_trans ?_ hle
    rw [if_pos hgen]
  · rw [if_neg hgen, SigmaFrameHom.map_bot]
    exact bot_le

end Reals
