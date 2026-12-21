/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CoinRegions
import LocaleLean.SigmaFrame.Regular

/-! # Gluing two copies along an open

An observable consists of a pair of tests agreeing on the shared open.
With a faithful law and a clopen-generated base this is fitted. If the
shared open is dense and proper, the glued σ-frame is not regular.
-/

open scoped ENNReal
namespace SigmaValuation
variable {X : Type*} [SigmaCompleteLattice X] (μ ν : SigmaValuation X)

/-- The equal mixture of two laws. -/
noncomputable def midpoint : SigmaValuation X where
  toFun a := (μ a + ν a) * 2⁻¹
  map_bot' := by simp
  monotone' _ _ le := mul_le_mul_left (add_le_add (μ.mono le) (ν.mono le)) _
  modular' a b := by
    rw [← add_mul, ← add_mul, add_add_add_comm, μ.modular, ν.modular, add_add_add_comm]
  σcontinuous' f hf := by
    rw [μ.σcontinuous hf, ν.σcontinuous hf, ← ENNReal.iSup_mul]
    exact congrArg (· * (2 : ℝ≥0∞)⁻¹)
      (ENNReal.iSup_add_iSup_of_monotone (μ.mono.comp hf) (ν.mono.comp hf))

instance midpoint_probability [IsProbabilityValuation μ] [IsProbabilityValuation ν] :
    IsProbabilityValuation (μ.midpoint ν) := by
  constructor
  change (μ ⊤ + ν ⊤) * (2 : ℝ≥0∞)⁻¹ = 1
  rw [IsProbabilityValuation.measure_top, IsProbabilityValuation.measure_top,
    show (1 : ℝ≥0∞) + 1 = 2 by norm_num]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

theorem midpoint_eq_iff [IsFiniteValuation μ] [IsFiniteValuation ν] {a b : X} (le : a ≤ b) :
    μ.midpoint ν a = μ.midpoint ν b ↔ μ a = μ b ∧ ν a = ν b := by
  change (μ a + ν a) * (2 : ℝ≥0∞)⁻¹ = (μ b + ν b) * (2 : ℝ≥0∞)⁻¹ ↔ _
  rw [ENNReal.mul_left_inj (by norm_num) (by norm_num)]
  have x := μ.mono le
  have y := ν.mono le
  exact ⟨fun e => ⟨x.eq_or_lt.resolve_right fun lt =>
    (ENNReal.add_lt_add_of_lt_of_le (ν.measure_ne_top _) lt y).ne e,
    y.eq_or_lt.resolve_right fun lt =>
    (ENNReal.add_lt_add_of_le_of_lt (μ.measure_ne_top _) x lt).ne e⟩,
    fun h => congrArg₂ (· + ·) h.1 h.2⟩

end SigmaValuation

namespace LocaleLean.Integration
open SigmaCompleteLattice SigmaSublocale SigmaValuation
variable {X : Type*} [SigmaFrame X]

/-- Two copies with the part over u identified. -/
def Doubled (u : X) := {p : X × X // p.1 ⊓ u = p.2 ⊓ u}

namespace Doubled
variable (u : X)

instance : PartialOrder (Doubled u) := inferInstanceAs (PartialOrder (Subtype _))

def fst (a : Doubled u) : X := a.val.1
def snd (a : Doubled u) : X := a.val.2

theorem agree (a : Doubled u) : fst u a ⊓ u = snd u a ⊓ u := a.property

@[ext] theorem ext {a b : Doubled u} (h : fst u a = fst u b) (k : snd u a = snd u b) :
    a = b := Subtype.ext (Prod.ext h k)

instance : SigmaFrame (Doubled u) where
  inf a b := ⟨(fst u a ⊓ fst u b, snd u a ⊓ snd u b), by
    change fst u a ⊓ fst u b ⊓ u = snd u a ⊓ snd u b ⊓ u
    rw [inf_right_comm, agree u a, inf_right_comm, inf_assoc, agree u b, inf_assoc]⟩
  sup a b := ⟨(fst u a ⊔ fst u b, snd u a ⊔ snd u b), by
    change (fst u a ⊔ fst u b) ⊓ u = (snd u a ⊔ snd u b) ⊓ u
    rw [inf_sup_right, agree u a, agree u b, inf_sup_right]⟩
  top := ⟨(⊤, ⊤), rfl⟩
  bot := ⟨(⊥, ⊥), rfl⟩
  inf_le_left _ _ := ⟨inf_le_left, inf_le_left⟩
  inf_le_right _ _ := ⟨inf_le_right, inf_le_right⟩
  le_inf _ _ _ h k := ⟨le_inf h.1 k.1, le_inf h.2 k.2⟩
  le_sup_left _ _ := ⟨le_sup_left, le_sup_left⟩
  le_sup_right _ _ := ⟨le_sup_right, le_sup_right⟩
  sup_le _ _ _ h k := ⟨sup_le h.1 k.1, sup_le h.2 k.2⟩
  le_top _ := ⟨le_top, le_top⟩
  bot_le _ := ⟨bot_le, bot_le⟩
  σSup f := ⟨(σSup (fst u ∘ f), σSup (snd u ∘ f)), by
    change σSup (fst u ∘ f) ⊓ u = σSup (snd u ∘ f) ⊓ u
    rw [SigmaFrame.σSup_inf_eq, SigmaFrame.σSup_inf_eq]
    exact congrArg σSup (funext fun i => agree u (f i))⟩
  le_σSup f i := ⟨le_σSup (fst u ∘ f) i, le_σSup (snd u ∘ f) i⟩
  σSup_le _ _ h := ⟨σSup_le _ _ fun i => (h i).1, σSup_le _ _ fun i => (h i).2⟩
  inf_σSup_le a f := ⟨(SigmaFrame.inf_σSup_eq (fst u a) (fst u ∘ f)).le,
    (SigmaFrame.inf_σSup_eq (snd u a) (snd u ∘ f)).le⟩

def first : Doubled u →σ X where
  toFun := fst u
  map_bot' := rfl
  map_top' := rfl
  map_inf' _ _ := rfl
  map_σSup' _ := rfl

def second : Doubled u →σ X where
  toFun := snd u
  map_bot' := rfl
  map_top' := rfl
  map_inf' _ _ := rfl
  map_σSup' _ := rfl


def diag : X →σ Doubled u where
  toFun a := ⟨(a,a), rfl⟩
  map_bot' := rfl
  map_top' := rfl
  map_inf' _ _ := rfl
  map_σSup' _ := rfl

def swap (a : Doubled u) : Doubled u := ⟨(snd u a, fst u a), (agree u a).symm⟩

def left (a : X) : Doubled u := ⟨(a, a ⊓ u), (inf_assoc a u u ▸ by rw [inf_idem])⟩
def right (a : X) : Doubled u := swap u (left u a)
def side : Doubled u := ⟨(⊤, u), by change (⊤ : X) ⊓ u = u ⊓ u; simp⟩

theorem left_le (a : X) (b : Doubled u) : left u a ≤ b ↔ a ≤ fst u b := by
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  exact (inf_le_inf_right u h).trans ((agree u b).le.trans inf_le_left)

theorem right_le (a : X) (b : Doubled u) : right u a ≤ b ↔ a ≤ snd u b :=
  ⟨fun h => h.2, fun h => ⟨(inf_le_inf_right u h).trans ((agree u b).ge.trans inf_le_left), h⟩⟩

theorem basis (b : SigmaFrame.HasCountableBasis X) :
    SigmaFrame.HasCountableBasis (Doubled u) := by
  obtain ⟨d, hd⟩ := b
  let f (i : ℕ) := if i % 2 = 0 then left u (d (i / 2)) else right u (d (i / 2))
  refine ⟨f, fun a b h => ⟨hd _ _ fun i hi => ?_, hd _ _ fun i hi => ?_⟩⟩
  · have k := h (2 * i)
    simp only [f, Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
      left_le] at k
    exact k hi
  have eq : f (2*i + 1) = right u (d i) := by
    unfold f
    rw [ite_eq_right (by omega), show (2*i+1)/2 = i by omega]
  have k := h (2*i + 1)
  rw [eq, right_le, right_le] at k
  exact k hi


/-- Each copy is chosen with probability one half. -/
noncomputable def law (μ : SigmaValuation X) : SigmaValuation (Doubled u) :=
  (μ.map (first u)).midpoint (μ.map (second u))

instance law_probability (μ : SigmaValuation X) [μ.IsProbabilityValuation] :
    (law u μ).IsProbabilityValuation := by
  have a : (μ.map (first u)).IsProbabilityValuation :=
    ⟨IsProbabilityValuation.measure_top (μ := μ)⟩
  have b : (μ.map (second u)).IsProbabilityValuation :=
    ⟨IsProbabilityValuation.measure_top (μ := μ)⟩
  unfold law
  infer_instance

theorem faithful {μ : SigmaValuation X} [μ.IsFiniteValuation] (h : Random.IsFaithful μ) :
    Random.IsFaithful (law u μ) := by
  have a : (μ.map (first u)).IsFiniteValuation := ⟨μ.measure_ne_top ⊤⟩
  have b : (μ.map (second u)).IsFiniteValuation := ⟨μ.measure_ne_top ⊤⟩
  intro v w le eq
  have pair := (midpoint_eq_iff (μ.map (first u)) (μ.map (second u)) le).mp eq
  exact ext u (h _ _ le.1 pair.1) (h _ _ le.2 pair.2)

private theorem small (g : ClopenGenerated X) {a b : X} (miss : ¬ a ≤ b) :
    ∃ c : Clopen X, c.elt ≤ a ∧ ¬ c.elt ≤ b := by
  obtain ⟨f, rfl⟩ := g a
  obtain ⟨i, h⟩ := not_forall.mp (mt σSup_le_iff.mpr miss)
  exact ⟨f i, le_σSup (fun j => (f j).elt) i, h⟩

/-- If the disagreement lies in the overlap, a diagonal clopen
separates it. Otherwise isolate one side modulo the smaller test. -/
private theorem separate_left (g : ClopenGenerated X) (a b : Doubled u)
    (miss : ¬ fst u a ≤ fst u b) :
    ∃ c d : Doubled u, a ⊔ c = ⊤ ∧ ¬ d ≤ b ∧ d ⊓ c ≤ b := by
  by_cases overlap : fst u a ⊓ u ≤ fst u b
  · obtain ⟨p, pa, pb⟩ := small g miss
    let c := swap u (side u) ⊔ diag u p.compl
    refine ⟨c, left u p.elt, ext u ?_ ?_, mt (left_le u _ _).mp pb, ?_⟩
    · change fst u a ⊔ (u ⊔ p.compl) = ⊤
      exact top_unique (p.isCompl'.sup_eq_top.ge.trans
        (sup_le_sup pa le_sup_right))
    · change snd u a ⊔ (⊤ ⊔ p.compl) = ⊤
      simp
    have le : p.elt ⊓ u ≤ fst u b := (inf_le_inf_right u pa).trans overlap
    refine ⟨?_, ?_⟩
    · change p.elt ⊓ (u ⊔ p.compl) ≤ fst u b
      rw [inf_sup_left, p.isCompl'.inf_eq_bot, sup_bot_eq]
      exact le
    exact inf_le_left.trans ((le_inf le inf_le_right).trans ((agree u b).le.trans inf_le_left))
  obtain ⟨p, pa, pb⟩ := small g overlap
  have sub : p.elt ≤ snd u a :=
    pa.trans ((agree u a).le.trans inf_le_left)
  have top := p.isCompl'.sup_eq_top
  refine ⟨diag u p.compl, diag u p.elt, ext u ?_ ?_, fun h => pb h.1, ?_⟩
  · exact top_unique (top.ge.trans (sup_le_sup_right (pa.trans inf_le_left) _))
  · exact top_unique (top.ge.trans (sup_le_sup_right sub _))
  exact ⟨p.isCompl'.inf_eq_bot.le.trans bot_le, p.isCompl'.inf_eq_bot.le.trans bot_le⟩

theorem separates (gen : ClopenGenerated X) : Conditioning.Separates (Doubled u) := by
  intro a b miss
  by_cases left : fst u a ≤ fst u b
  · obtain ⟨c, d, eq, ne, le⟩ := separate_left u gen (swap u a) (swap u b)
      (fun e => miss ⟨left, e⟩)
    exact ⟨swap u c, swap u d, congrArg (swap u) eq, fun h => ne ⟨h.2, h.1⟩, le.2, le.1⟩
  exact separate_left u gen a b left

theorem fitted {μ : SigmaValuation X} [μ.IsFiniteValuation] (faith : Random.IsFaithful μ)
    (gen : ClopenGenerated X) : IsFitted (Doubled u) :=
  Conditioning.fitted_of_separates (faithful u faith) (separates u gen)

/-- A test well inside the first side cannot reach its private closed part. -/
theorem inside (dense : ∀ v, v ⊓ u = ⊥ → v = ⊥) {a : Doubled u}
    (h : RatherBelow a (side u)) : fst u a ≤ u := by
  obtain ⟨c, dis, cov⟩ := h
  have e : fst u a ⊓ fst u c = ⊥ := congrArg (fst u) dis
  have t : u ⊔ snd u c = ⊤ := congrArg (snd u) cov
  have z : fst u a ⊓ snd u c = ⊥ := by
    apply dense
    rw [inf_assoc, ← agree, ← inf_assoc, e, bot_inf_eq]
  calc
    fst u a = fst u a ⊓ (u ⊔ snd u c) := by rw [t, inf_top_eq]
    _ ≤ u := by rw [inf_sup_left, z, sup_bot_eq]; exact inf_le_right

theorem not_regular (dense : ∀ v, v ⊓ u = ⊥ → v = ⊥) (proper : u ≠ ⊤) :
    ¬ IsRegularσFrame (Doubled u) := by
  intro reg
  obtain ⟨f, h, e⟩ := reg.exists_rather_below (side u)
  have eq : ⊤ = σSup (fst u ∘ f) := congrArg (fst u) e
  exact proper (top_unique (eq.le.trans (σSup_le _ _ fun i => inside u dense (h i))))

/-- The diagonal tests suffice on the whole first side. -/
theorem open_generated (gen : ClopenGenerated X) :
    ClopenGenerated (openSub (side u)).Quotient := by
  apply gen.map ((SigmaSublocale.Quotient.mkHom _).comp (diag u))
  intro a
  induction a using SigmaSublocale.Quotient.inductionOn
  rename_i b
  refine ⟨fst u b, SigmaSublocale.Quotient.mk_eq_mk.mpr ?_⟩
  change diag u (fst u b) ⊓ side u = b ⊓ side u
  exact ext u rfl (agree u b)

/-- On the complementary closed part only the second component matters. -/
theorem closed_generated (gen : ClopenGenerated X) :
    ClopenGenerated (closedSub (side u)).Quotient := by
  apply gen.map ((SigmaSublocale.Quotient.mkHom _).comp (diag u))
  intro a
  induction a using SigmaSublocale.Quotient.inductionOn
  rename_i b
  refine ⟨snd u b, SigmaSublocale.Quotient.mk_eq_mk.mpr ?_⟩
  change diag u (snd u b) ⊔ side u = b ⊔ side u
  exact ext u ((sup_top_eq (a := snd u b)).trans (sup_top_eq (a := fst u b)).symm) rfl

theorem closed_ne (proper : u ≠ ⊤) : closedSub (side u) ≠ ⊥ :=
  fun e => proper (congrArg (snd u) ((closed_eq_bot_iff _).mp e))

theorem open_ne [Nontrivial X] : openSub (side u) ≠ ⊥ := by
  intro eq
  have h : side u = ⊥ := bot_unique (openSub_le_openSub_iff.mp (eq.trans openSub_bot.symm).le)
  exact top_ne_bot (congrArg (fst u) h)

end Doubled
end LocaleLean.Integration
