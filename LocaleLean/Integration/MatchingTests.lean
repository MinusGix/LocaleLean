/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ClopenCuts

/-! # Matching two lists of tests with the same joint prices

Each step can request an arbitrary new clopen on either side. We obtain
a single relation covering both sequences and preserving the prices of
all countable unions of paired tests.
-/

namespace LocaleLean.Integration.ClopenCuts
open SigmaValuation SigmaCompleteLattice Filter
noncomputable section
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
  (μ : SigmaValuation X) (ν : SigmaValuation Y)

/-- Each finite pattern of answers has the same cost inside A and B. -/
def Match : List (Clopen X × Clopen Y) → Clopen X → Clopen Y → Prop
  | [], A, B => cost μ A = cost ν B
  | (C, D) :: l, A, B =>
      Match l (A ⊓ C) (B ⊓ D) ∧ Match l (A ⊓ Cᶜ) (B ⊓ Dᶜ)

/-- A clopen can be cut at every price between zero and its own price. -/
def Divisible : Prop :=
  ∀ (C : Clopen X) (s : ℝ), 0 ≤ s → s ≤ cost μ C → ∃ D : Clopen X, D ≤ C ∧ cost μ D = s

variable {μ ν} {l : List (Clopen X × Clopen Y)}
  {A C : Clopen X} {B D : Clopen Y}

theorem Match.swap (h : Match μ ν l A B) : Match ν μ (l.map Prod.swap) B A := by
  induction l generalizing A B with
  | nil => exact Eq.symm h
  | cons p l ih =>
    rcases p with ⟨C, D⟩
    rw [Match] at h
    exact ⟨ih h.1, ih h.2⟩

theorem Match.bot : Match μ ν l ⊥ ⊥ := by
  induction l with
  | nil => simp [Match]
  | cons p l ih => rcases p with ⟨C, D⟩; simpa [Match] using ih

variable [IsFiniteValuation μ] [IsFiniteValuation ν]

theorem Match.mass (h : Match μ ν l A B) : cost μ A = cost ν B := by
  induction l generalizing A B with
  | nil => exact h
  | cons p l ih =>
    rcases p with ⟨C, D⟩
    rw [Match] at h
    rw [← split μ A C, ← split ν B D, ih h.1, ih h.2]

theorem Match.rest (h : Match μ ν l A B) (k : Match μ ν l (A ⊓ C) (B ⊓ D)) :
    Match μ ν l (A ⊓ Cᶜ) (B ⊓ Dᶜ) := by
  induction l generalizing A B with
  | nil =>
    rw [Match] at h k ⊢
    linarith [split μ A C, split ν B D]
  | cons p l ih =>
    rcases p with ⟨U, V⟩
    rw [Match] at h k ⊢
    simp only [inf_right_comm A C, inf_right_comm B D] at k
    rw [inf_right_comm A Cᶜ U, inf_right_comm B Dᶜ V,
      inf_right_comm A Cᶜ Uᶜ, inf_right_comm B Dᶜ Vᶜ]
    exact ⟨ih h.1 k.1, ih h.2 k.2⟩

/-- Within each old cell, cut the requested mass out of its partner. -/
theorem Match.cut (h : Match μ ν l A B) (div : Divisible ν) (C : Clopen X) :
    ∃ D ≤ B, Match μ ν l (A ⊓ C) D := by
  induction l generalizing A B with
  | nil =>
    obtain ⟨D, le, eq⟩ := div B _ (nonneg μ (A ⊓ C))
      ((mono μ inf_le_left).trans h.mass.le)
    exact ⟨D, le, eq.symm⟩
  | cons p l ih =>
    rcases p with ⟨U, V⟩
    rw [Match] at h
    obtain ⟨D, hd, md⟩ := ih h.1
    obtain ⟨E, he, me⟩ := ih h.2
    have d := hd.trans inf_le_right
    have e := he.trans inf_le_right
    refine ⟨D ⊔ E, sup_le (hd.trans inf_le_left) (he.trans inf_le_left), ?_⟩
    rw [Match, inf_right_comm A C U, inf_right_comm A C Uᶜ, inf_sup_right,
      inf_sup_right, inf_eq_left.mpr d, inf_eq_left.mpr e,
      (disjoint_compl_right.mono_left d).eq_bot, (disjoint_compl_left.mono_left e).eq_bot,
      bot_sup_eq, sup_bot_eq]
    exact ⟨md, me⟩

theorem Match.forth (h : Match μ ν l ⊤ ⊤) (div : Divisible ν) (C : Clopen X) :
    ∃ D : Clopen Y, Match μ ν ((C, D) :: l) ⊤ ⊤ := by
  obtain ⟨D, _, k⟩ := h.cut div C
  have m : Match μ ν l (⊤ ⊓ C) (⊤ ⊓ D) := by simpa using k
  exact ⟨D, m, h.rest m⟩

theorem Match.back (h : Match μ ν l ⊤ ⊤) (div : Divisible μ) (D : Clopen Y) :
    ∃ C : Clopen X, Match μ ν ((C, D) :: l) ⊤ ⊤ := by
  obtain ⟨C, k⟩ := h.swap.forth div D
  exact ⟨C, by simpa [Function.comp_def] using k.swap⟩


/-- Deleting these two tests preserves equality of every cell price. -/
def Paired (μ : SigmaValuation X) (ν : SigmaValuation Y)
    (l : List (Clopen X × Clopen Y)) (C : Clopen X) (D : Clopen Y) : Prop :=
  ∀ A B, Match μ ν l A B → Match μ ν l (A ⊓ Cᶜ) (B ⊓ Dᶜ)

section
omit [IsFiniteValuation μ] [IsFiniteValuation ν]

theorem Paired.of_mem (mem : (C, D) ∈ l) : Paired μ ν l C D := by
  induction l with
  | nil => simp at mem
  | cons p l ih =>
    rcases p with ⟨U, V⟩
    intro A B h
    rw [Match] at h ⊢
    rcases List.mem_cons.mp mem with eq | mem
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      simp only [inf_assoc, compl_inf_self, inf_idem, inf_bot_eq]
      exact ⟨Match.bot, h.2⟩
    rw [inf_right_comm A Cᶜ U, inf_right_comm B Dᶜ V,
      inf_right_comm A Cᶜ Uᶜ, inf_right_comm B Dᶜ Vᶜ]
    exact ⟨ih mem _ _ h.1, ih mem _ _ h.2⟩

theorem Paired.bot : Paired μ ν l ⊥ ⊥ := by
  intro A B h
  simpa using h

theorem Paired.sup (h : Paired μ ν l A B) (k : Paired μ ν l C D) :
    Paired μ ν l (A ⊔ C) (B ⊔ D) := by
  intro U V m
  rw [compl_sup, compl_sup, ← inf_assoc, ← inf_assoc]
  exact k _ _ (h _ _ m)

end

theorem Paired.cost_eq (h : Paired μ ν l C D) (m : Match μ ν l ⊤ ⊤) :
    cost μ C = cost ν D := by
  have hc : cost μ Cᶜ = cost ν Dᶜ := by simpa using (h _ _ m).mass
  linarith [compl μ C, compl ν D, m.mass]

/-- A single relation on tests that works simultaneously for both lists. -/
structure Coupling (μ : SigmaValuation X) (ν : SigmaValuation Y)
    (x : ℕ → Clopen X) (y : ℕ → Clopen Y) where
  rel : Clopen X → Clopen Y → Prop
  bot : rel ⊥ ⊥
  sup : ∀ {A B C D}, rel A B → rel C D → rel (A ⊔ C) (B ⊔ D)
  mass : ∀ {A B}, rel A B → cost μ A = cost ν B
  forth : ∀ i, ∃ D, rel (x i) D
  back : ∀ i, ∃ C, rel C (y i)

/-- Extend a finite price table one requested test at a time, in both directions. -/
theorem coupling (total : cost μ ⊤ = cost ν ⊤) (dx : Divisible μ) (dy : Divisible ν)
    (x : ℕ → Clopen X) (y : ℕ → Clopen Y) : Nonempty (Coupling μ ν x y) := by
  let L := {l : List (Clopen X × Clopen Y) // Match μ ν l ⊤ ⊤}
  have step (i : ℕ) (p : L) : ∃ q : L, p.val ⊆ q.val ∧
      (∃ D, (x i, D) ∈ q.val) ∧ (∃ C, (C, y i) ∈ q.val) := by
    obtain ⟨D, h⟩ := p.property.forth dy (x i)
    obtain ⟨C, k⟩ := h.back dx (y i)
    exact ⟨⟨(C, y i) :: (x i, D) :: p.val, k⟩,
      fun _ mem => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem),
      ⟨D, by simp⟩, ⟨C, by simp⟩⟩
  choose next h using step
  let run : ℕ → L := Nat.rec ⟨[], total⟩ next
  let R := fun A B => ∀ᶠ n in atTop, Paired μ ν (run n).val A B
  have admit {A B} {i : ℕ} (mem : (A, B) ∈ (run i).val) : R A B := by
    refine eventually_atTop.mpr ⟨i, fun j le => Paired.of_mem ?_⟩
    induction j, le using Nat.le_induction with
    | base => exact mem
    | succ k _ ih => exact (h k (run k)).1 ih
  refine ⟨⟨R, .of_forall fun _ => Paired.bot, fun h k =>
    (h.and k).mono fun _ both => both.1.sup both.2, ?_, ?_, ?_⟩⟩
  · intro A B hab
    obtain ⟨n, hn⟩ := hab.exists
    exact hn.cost_eq (run n).property
  · intro i
    obtain ⟨D, mem⟩ := (h i (run i)).2.1
    exact ⟨D, admit (i := i + 1) mem⟩
  intro i
  obtain ⟨C, mem⟩ := (h i (run i)).2.2
  exact ⟨C, admit (i := i + 1) mem⟩


/-- A countable basis made of complemented tests. -/
def Basis (x : ℕ → Clopen X) : Prop :=
  ∀ u v : X, (∀ i, (x i).elt ≤ u → (x i).elt ≤ v) → u ≤ v

theorem basis (b : SigmaFrame.HasCountableBasis X) (g : ClopenGenerated X) :
    ∃ x : ℕ → Clopen X, Basis x := by
  obtain ⟨d, hd⟩ := b
  choose c hc using fun n => g (d n)
  let x (n : ℕ) := c n.unpair.1 n.unpair.2
  have eq (i j : ℕ) : x (Nat.pair i j) = c i j := by simp [x]
  refine ⟨x, fun u v h => hd u v fun i sub => ?_⟩
  rw [← hc i] at sub ⊢
  refine σSup_le _ _ fun j => ?_
  rw [← eq]
  apply h
  rw [eq]
  exact (le_σSup (fun k => (c i k).elt) j).trans sub

namespace Coupling
variable {x : ℕ → Clopen X} {y : ℕ → Clopen Y} (p : Coupling μ ν x y)

/-- The relation on opens obtained by taking paired countable unions. -/
def lift (u : X) (v : Y) : Prop :=
  ∃ (f : ℕ → Clopen X) (g : ℕ → Clopen Y), (∀ n, p.rel (f n) (g n)) ∧
    σSup (fun i => (f i).elt) = u ∧ σSup (fun i => (g i).elt) = v

section
omit [IsFiniteValuation μ] [IsFiniteValuation ν]

theorem left (bx : Basis x) (u : X) : ∃ v, p.lift u v := by
  classical
  choose z hz using p.forth
  let f i := if (x i).elt ≤ u then x i else ⊥
  let g i := if (x i).elt ≤ u then z i else ⊥
  refine ⟨_, f, g, fun i => ?_, le_antisymm (σSup_le _ _ fun i => ?_)
    (bx _ _ fun i sub => ?_), rfl⟩
  · unfold f g
    split
    · exact hz i
    exact p.bot
  · unfold f
    split
    · assumption
    exact bot_le (α := X)
  simpa only [f, ite_eq_left sub] using le_σSup (fun j => (f j).elt) i

theorem right (by' : Basis y) (v : Y) : ∃ u, p.lift u v := by
  classical
  choose z hz using p.back
  let f i := if (y i).elt ≤ v then z i else ⊥
  let g i := if (y i).elt ≤ v then y i else ⊥
  refine ⟨_, f, g, fun i => ?_, rfl, le_antisymm (σSup_le _ _ fun i => ?_)
    (by' _ _ fun i sub => ?_)⟩
  · unfold f g
    split
    · exact hz i
    exact p.bot
  · unfold g
    split
    · assumption
    exact bot_le (α := Y)
  simpa only [g, ite_eq_left sub] using le_σSup (fun j => (g j).elt) i

private theorem unions (f g : ℕ → Clopen X) :
    σSup (fun i => (f i ⊔ g i).elt) =
      σSup (fun i => (f i).elt) ⊔ σSup (fun i => (g i).elt) := by
  exact le_antisymm (σSup_le _ _ fun i => sup_le_sup
    (le_σSup (fun j => (f j).elt) i) (le_σSup (fun j => (g j).elt) i))
    (sup_le (σSup_le _ _ fun i => (le_sup_left : (f i).elt ≤ (f i ⊔ g i).elt).trans
      (le_σSup (fun j => (f j ⊔ g j).elt) i))
      (σSup_le _ _ fun i => (le_sup_right : (g i).elt ≤ (f i ⊔ g i).elt).trans
      (le_σSup (fun j => (f j ⊔ g j).elt) i)))

theorem lift_sup {u w : X} {v z : Y} (a : p.lift u v) (b : p.lift w z) :
    p.lift (u ⊔ w) (v ⊔ z) := by
  obtain ⟨f, g, h, rfl, rfl⟩ := a
  obtain ⟨f', g', h', rfl, rfl⟩ := b
  exact ⟨fun i => f i ⊔ f' i, fun i => g i ⊔ g' i, fun i => p.sup (h i) (h' i),
    unions _ _, unions _ _⟩

end

theorem lift_mass {u : X} {v : Y} (a : p.lift u v) : μ u = ν v := by
  obtain ⟨f, g, h, rfl, rfl⟩ := a
  rw [cost_union, cost_union]
  apply iSup_congr
  intro n
  apply (ENNReal.toReal_eq_toReal_iff' (μ.measure_ne_top _) (ν.measure_ne_top _)).mp
  apply p.mass
  induction n with
  | zero => exact p.bot
  | succ n ih => exact p.sup (h n) ih

theorem lift_le_iff (fx : Random.IsFaithful μ) (fy : Random.IsFaithful ν)
    {u w : X} {v z : Y} (a : p.lift u v) (b : p.lift w z) : u ≤ w ↔ v ≤ z := by
  have eq := p.lift_mass (p.lift_sup a b)
  constructor
  · intro le
    rw [sup_eq_right.mpr le, p.lift_mass b] at eq
    exact le_sup_left.trans (fy _ _ le_sup_right eq).ge
  intro le
  rw [sup_eq_right.mpr le, ← p.lift_mass b] at eq
  exact le_sup_left.trans (fx _ _ le_sup_right eq.symm).ge

/-- The joint price table determines an isomorphism of whole σ-frames. -/
theorem iso (fx : Random.IsFaithful μ) (fy : Random.IsFaithful ν)
    (bx : Basis x) (by' : Basis y) : ∃ e : X ≃o Y, ∀ u, p.lift u (e u) := by
  choose f hf using p.left bx
  have mono (u w) : f u ≤ f w ↔ u ≤ w := (p.lift_le_iff fx fy (hf u) (hf w)).symm
  have onto : Function.Surjective f := by
    intro v
    obtain ⟨u, h⟩ := p.right by' v
    exact ⟨u, le_antisymm ((p.lift_le_iff fx fy (hf u) h).mp le_rfl)
      ((p.lift_le_iff fx fy h (hf u)).mp le_rfl)⟩
  exact ⟨OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff f mono) onto, hf⟩

end Coupling

/-- Classification with hypotheses separating the back-and-forth argument
from the existence of cuts. -/
theorem iso_of_divisible (fx : Random.IsFaithful μ) (fy : Random.IsFaithful ν)
    (total : μ ⊤ = ν ⊤) (dx : Divisible μ) (dy : Divisible ν)
    (bx : SigmaFrame.HasCountableBasis X) (by' : SigmaFrame.HasCountableBasis Y)
    (gx : ClopenGenerated X) (gy : ClopenGenerated Y) :
    ∃ e : X ≃o Y, ∀ u, μ u = ν (e u) := by
  obtain ⟨x, hx⟩ := basis bx gx
  obtain ⟨y, hy⟩ := basis by' gy
  obtain ⟨p⟩ := coupling (congrArg ENNReal.toReal total : cost μ ⊤ = cost ν ⊤) dx dy x y
  obtain ⟨e, h⟩ := p.iso fx fy hx hy
  exact ⟨e, fun u => p.lift_mass (h u)⟩

/-- Countably based clopen-generated pointless σ-locales with faithful
finite laws of the same total mass have isomorphic measured logics. -/
theorem classification (fx : Random.IsFaithful μ) (fy : Random.IsFaithful ν)
    (total : μ ⊤ = ν ⊤)
    (ax : ∀ A : SigmaSublocale X, ¬ IsAtom A) (ay : ∀ B : SigmaSublocale Y, ¬ IsAtom B)
    (bx : SigmaFrame.HasCountableBasis X) (by' : SigmaFrame.HasCountableBasis Y)
    (gx : ClopenGenerated X) (gy : ClopenGenerated Y) :
    ∃ e : X ≃o Y, ∀ u, μ u = ν (e u) :=
  iso_of_divisible fx fy total (fun C _ => cut fx gx ax C) (fun D _ => cut fy gy ay D)
    bx by' gx gy

end
end LocaleLean.Integration.ClopenCuts
