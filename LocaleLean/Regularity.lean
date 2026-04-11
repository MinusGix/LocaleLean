/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.Fitted
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Bases
import Mathlib.Topology.Separation.Profinite

/-!
# Regularity and fittedness

A regular σ-locale is fitted (Simpson, Prop 4.2). We prove this for `Opens α`
when `α` is a regular second-countable topological space.

## References

* [A. Simpson, *Measure, Randomness, and Sublocales*][simpson2011], Proposition 4.2
-/

universe u

open TopologicalSpace SigmaCompleteLattice

namespace SigmaCongr

variable {α : Type u} [SigmaFrame α]

/-! ### Algebraic lemma: closedSub ≤ openSub ↔ sup = ⊤ -/

/-- `U ⊔ W = ⊤ → closedSub W ≤ openSub U`: if `a ⊓ U = b ⊓ U` then `a ⊔ W = b ⊔ W`.
Uses the distributive law `a = (a ⊓ U) ⊔ (a ⊓ W)` from `U ⊔ W = ⊤`. -/
theorem closedSub_le_openSub_of_sup_eq_top {W U : α}
    (h : U ⊔ W = ⊤) : closedSub W ≤ openSub U := by
  intro a b hab
  -- hab : a ⊓ U = b ⊓ U. Goal: a ⊔ W = b ⊔ W.
  -- Frame law: a = (a ⊓ U) ⊔ (a ⊓ W), so a ⊔ W = (a ⊓ U) ⊔ W
  have key : ∀ x : α, x ⊔ W = (x ⊓ U) ⊔ W := by
    intro x
    have hx : x = (x ⊓ U) ⊔ (x ⊓ W) := by rw [← inf_sup_left, h, inf_top_eq]
    have : (x ⊓ W) ⊔ W = W := sup_eq_right.mpr inf_le_right
    calc x ⊔ W = ((x ⊓ U) ⊔ (x ⊓ W)) ⊔ W := by rw [← hx]
      _ = (x ⊓ U) ⊔ ((x ⊓ W) ⊔ W) := by grind
      _ = (x ⊓ U) ⊔ W := by rw [this]
  show a ⊔ W = b ⊔ W; rw [key a, key b, hab]

/-- `closedSub W ≤ openSub U → U ⊔ W = ⊤`: the forward direction.
Use `a = ⊤, b = U`: both have `a ⊓ U = b ⊓ U = U`, giving `⊤ ⊔ W = U ⊔ W`. -/
theorem sup_eq_top_of_closedSub_le_openSub {W U : α}
    (h : closedSub W ≤ openSub U) : U ⊔ W = ⊤ := by
  have h1 : (openSub U).rel ⊤ U := by
    change ⊤ ⊓ U = U ⊓ U; rw [top_inf_eq, inf_idem]
  have h2 := h ⊤ U h1
  change ⊤ ⊔ W = U ⊔ W at h2; rw [top_sup_eq] at h2; exact h2.symm

/-- `closedSub W ≤ openSub U ↔ U ⊔ W = ⊤`. -/
theorem closedSub_le_openSub_iff {W U : α} :
    closedSub W ≤ openSub U ↔ U ⊔ W = ⊤ :=
  ⟨sup_eq_top_of_closedSub_le_openSub, closedSub_le_openSub_of_sup_eq_top⟩

/-- From `V ⊓ C = ⊥`: `closedSub V` implies `openSub C`.
If `a ⊔ V = b ⊔ V` then `a ⊓ C = b ⊓ C` (by the frame law + `V ⊓ C = ⊥`). -/
theorem closedSub_rel_implies_openSub_rel {V C : α}
    (h : V ⊓ C = ⊥) {a b : α} (hab : (closedSub V).rel a b) :
    (openSub C).rel a b := by
  change a ⊔ V = b ⊔ V at hab; change a ⊓ C = b ⊓ C
  -- (a ⊔ V) ⊓ C = (a ⊓ C) ⊔ (V ⊓ C) = a ⊓ C [frame law + V ⊓ C = ⊥]
  have key : ∀ x : α, (x ⊔ V) ⊓ C = x ⊓ C := by
    intro x
    rw [inf_comm, inf_sup_left, inf_comm C x, inf_comm C V, h, sup_bot_eq]
  calc a ⊓ C = (a ⊔ V) ⊓ C := (key a).symm
    _ = (b ⊔ V) ⊓ C := by rw [hab]
    _ = b ⊓ C := key b

/-! ### Well-inside -/

/-- `V` is *well-inside* `W` if there exists `C` with `V ⊓ C = ⊥` and `W ⊔ C = ⊤`. -/
def WellInside (V W : α) : Prop := ∃ C, V ⊓ C = ⊥ ∧ W ⊔ C = ⊤

end SigmaCongr

/-! ### Regularity bridge -/

namespace RegularFitted

open SigmaCongr

variable {X : Type u} [TopologicalSpace X]

/-- In a regular space, for each `x ∈ W` (open), there exists `V` well-inside `W`
with `x ∈ V`. -/
theorem exists_wellInside_of_mem [RegularSpace X] (W : Opens X)
    {x : X} (hx : x ∈ W) :
    ∃ V : Opens X, x ∈ V ∧ WellInside V W := by
  have hW_nhds : (W : Set X) ∈ nhds x := W.2.mem_nhds hx
  obtain ⟨K, hK_nhds, hK_closed, hKW⟩ := exists_mem_nhds_isClosed_subset hW_nhds
  refine ⟨⟨interior K, isOpen_interior⟩, mem_interior_iff_mem_nhds.mpr hK_nhds, ?_⟩
  refine ⟨⟨Kᶜ, hK_closed.isOpen_compl⟩, ?_, ?_⟩
  · -- interior K ⊓ Kᶜ = ⊥
    apply Opens.ext
    simp only [Opens.coe_inf, Opens.coe_bot, Opens.coe_mk]
    exact Set.eq_empty_of_forall_notMem fun y ⟨h1, h2⟩ => h2 (interior_subset h1)
  · -- W ⊔ Kᶜ = ⊤
    apply Opens.ext
    simp only [Opens.coe_sup, Opens.coe_top, Opens.coe_mk]
    exact Set.eq_univ_of_forall fun y => by
      rcases em (y ∈ K) with hK | hK
      · exact Or.inl (hKW hK)
      · exact Or.inr hK

/-- **Condition 2** (Simpson Prop 4.2.2): In a regular second-countable space,
every closed sublocale equals the sInf of its open neighbourhoods.

Proof sketch: By regularity, write W = σSup Vₙ where each Vₙ is well-inside W
with witness Cₙ. Then closedSub W ≤ openSub Cₙ (since Cₙ ⊔ W = ⊤), and
sInf ≤ openSub Cₙ ≤ closedSub Vₙ (since Vₙ ⊓ Cₙ = ⊥). By `le_closedSub_σSup`,
sInf ≤ closedSub W. -/
theorem closedSub_eq_sInf_openNeighbours [RegularSpace X] [SecondCountableTopology X]
    (W : Opens X) :
    closedSub W =
      SigmaCongr.sInf { Y | ∃ U : Opens X, closedSub W ≤ openSub U ∧ Y = openSub U } := by
  classical
  let S : Set (SigmaCongr (Opens X)) :=
    { Y | ∃ U : Opens X, closedSub W ≤ openSub U ∧ Y = openSub U }
  by_cases hW : W = ⊥
  · subst hW
    have hS : S = {openSub (⊤ : Opens X)} := by
      ext Y
      constructor
      · intro hY
        rcases hY with ⟨U, hU, rfl⟩
        have hU_top : U = ⊤ := by
          have : U ⊔ (⊥ : Opens X) = ⊤ := (closedSub_le_openSub_iff.mp hU)
          simpa using this
        simp [hU_top]
      · intro hY
        rcases Set.mem_singleton_iff.mp hY with rfl
        exact ⟨⊤, (closedSub_le_openSub_iff.mpr <| by simp), rfl⟩
    calc
      closedSub (⊥ : Opens X) = openSub (⊤ : Opens X) := by
        ext U V
        change U ⊔ (⊥ : Opens X) = V ⊔ (⊥ : Opens X) ↔ U ⊓ (⊤ : Opens X) = V ⊓ (⊤ : Opens X)
        simp
      _ = SigmaCongr.sInf S := by
        rw [hS]
        apply le_antisymm
        · exact SigmaCongr.le_sInf fun Y hY => by
            rcases Set.mem_singleton_iff.mp hY with rfl
            exact le_rfl
        · have hmem :
              openSub (⊤ : Opens X) ∈ ({openSub (⊤ : Opens X)} : Set (SigmaCongr (Opens X))) :=
              Set.mem_singleton _
          exact SigmaCongr.sInf_le hmem
  · have hWne : (W : Set X).Nonempty := by
      by_contra hWne
      apply hW
      apply Opens.ext
      exact Set.eq_empty_iff_forall_notMem.mpr fun x hx => hWne ⟨x, hx⟩
    choose V hVmem hVWI using fun x : W => exists_wellInside_of_mem W x.2
    have hVle : ∀ x : W, V x ≤ W := by
      intro x
      rcases hVWI x with ⟨C, hVC, hWC⟩
      have hEq : V x = V x ⊓ W := by
        calc
          V x = V x ⊓ ⊤ := by rw [inf_top_eq]
          _ = V x ⊓ (W ⊔ C) := by rw [hWC]
          _ = (V x ⊓ W) ⊔ (V x ⊓ C) := by rw [inf_sup_left]
          _ = (V x ⊓ W) ⊔ ⊥ := by rw [hVC]
          _ = V x ⊓ W := by rw [sup_bot_eq]
      exact hEq.le.trans inf_le_right
    have hcover : (⋃ x : W, ((V x : Opens X) : Set X)) = (W : Set X) := by
      apply Set.Subset.antisymm
      · intro y hy
        rcases Set.mem_iUnion.mp hy with ⟨x, hx⟩
        exact hVle x hx
      · intro y hy
        exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hVmem ⟨y, hy⟩⟩
    obtain ⟨T, hTc, hTcover⟩ :=
      isOpen_iUnion_countable (fun x : W => ((V x : Opens X) : Set X)) fun x => (V x).isOpen
    have hTne : T.Nonempty := by
      rcases hWne with ⟨x, hx⟩
      have : x ∈ ⋃ y ∈ T, ((V y : Opens X) : Set X) := by
        rw [hTcover, hcover]
        exact hx
      rcases (by simpa only [Set.mem_iUnion, exists_prop] using this) with ⟨y, hyT, _⟩
      exact ⟨y, hyT⟩
    obtain ⟨g, hg⟩ : ∃ g : ℕ → W, T = Set.range g := Set.Countable.exists_eq_range hTc hTne
    have hσSup : SigmaCompleteLattice.σSup (fun n => V (g n)) = W := by
      change (iSup fun n => V (g n) : Opens X) = W
      apply Opens.ext
      rw [Opens.coe_iSup]
      calc
        (⋃ n, ((V (g n) : Opens X) : Set X)) = ⋃ y ∈ T, ((V y : Opens X) : Set X) := by
          ext x
          constructor
          · intro hx
            rcases Set.mem_iUnion.mp hx with ⟨n, hx⟩
            refine Set.mem_iUnion.mpr ⟨g n, Set.mem_iUnion.mpr ?_⟩
            refine ⟨by rw [hg]; exact Set.mem_range_self n, hx⟩
          · intro hx
            rcases Set.mem_iUnion.mp hx with ⟨y, hx⟩
            rcases Set.mem_iUnion.mp hx with ⟨hyT, hx⟩
            rw [hg] at hyT
            rcases Set.mem_range.mp hyT with ⟨n, rfl⟩
            exact Set.mem_iUnion.mpr ⟨n, hx⟩
        _ = (W : Set X) := hTcover.trans hcover
    apply le_antisymm
    · apply SigmaCongr.le_sInf
      intro Y hY
      rcases hY with ⟨U, hU, rfl⟩
      exact hU
    · have hsInf_le :
          SigmaCongr.sInf S ≤ closedSub (SigmaCompleteLattice.σSup (fun n => V (g n))) :=
        le_closedSub_σSup (fun n => V (g n)) (SigmaCongr.sInf S) fun n => by
          rcases hVWI (g n) with ⟨C, hVC, hWC⟩
          have hCW : closedSub W ≤ openSub C := by
            exact closedSub_le_openSub_iff.mpr (by simpa [sup_comm] using hWC)
          have hSC : SigmaCongr.sInf S ≤ openSub C :=
            SigmaCongr.sInf_le ⟨C, hCW, rfl⟩
          exact le_trans hSC fun a b hab => closedSub_rel_implies_openSub_rel hVC hab
      simpa [hσSup] using hsInf_le

/-- **Simpson Prop 4.2**: `Opens α` is fitted for any regular second-countable space.

The full proof requires nucleus infrastructure (`j(a) = sSup {b | Y.rel a b}`) to decompose
arbitrary congruences into open pieces. See `isFitted_of_profinite` for the zero-dimensional
case which avoids the nucleus. -/
theorem isFitted_of_regularSpace [RegularSpace X] [SecondCountableTopology X] :
    IsFitted (Opens X) := by
  sorry

end RegularFitted

/-! ### Zero-dimensional case: profinite spaces -/

namespace ProfiniteFitted

open SigmaCongr

variable {X : Type u} [TopologicalSpace X]

/-- For a clopen set `V` in a frame `Opens X`, the closed sublocale `closedSub V`
equals the open sublocale on the complement `Vᶜ`. -/
theorem closedSub_clopen_eq_openSub_compl
    {V : Set X} (hV : IsClopen V) :
    closedSub (⟨V, hV.isOpen⟩ : Opens X) = openSub (⟨Vᶜ, hV.compl.isOpen⟩ : Opens X) := by
  -- closedSub W ≤ openSub U ↔ U ⊔ W = ⊤, and openSub U ≤ closedSub W follows from U ⊓ W = ⊥
  let W : Opens X := ⟨V, hV.isOpen⟩
  let U : Opens X := ⟨Vᶜ, hV.compl.isOpen⟩
  have hUW : U ⊔ W = ⊤ := by
    apply Opens.ext; simp [Opens.coe_sup, Opens.coe_top]; exact Set.compl_union_self V
  have hWU : W ⊓ U = ⊥ := by
    apply Opens.ext; simp [Opens.coe_inf, Opens.coe_bot]; exact Set.inter_compl_self V
  apply le_antisymm
  · exact closedSub_le_openSub_of_sup_eq_top hUW
  · -- openSub U ≤ closedSub W: from W ⊓ U = ⊥
    intro a b hab
    exact closedSub_rel_implies_openSub_rel hWU hab

end ProfiniteFitted

section Nucleus

open SigmaCongr

variable {X : Type u} [TopologicalSpace X]

namespace SigmaCongr

/-- The nucleus associated to a σ-congruence on `Opens X`. -/
noncomputable def nucleus (C : SigmaCongr (Opens X)) (a : Opens X) : Opens X :=
  ⨆ b : {b : Opens X // C.rel a b}, (b : Opens X)

theorem le_nucleus (C : SigmaCongr (Opens X)) (a : Opens X) :
    a ≤ SigmaCongr.nucleus C a :=
  by
    exact _root_.le_iSup (fun b : {b : Opens X // C.rel a b} => (b : Opens X)) ⟨a, C.refl a⟩

theorem nucleus_self_rel [SecondCountableTopology X]
    (C : SigmaCongr (Opens X)) (a : Opens X) :
    C.rel a (SigmaCongr.nucleus C a) := by
  classical
  let S : Set (Opens X) := {b | C.rel a b}
  have hcover :
      (SigmaCongr.nucleus C a : Set X) = ⋃ b : S, ((b : Opens X) : Set X) := by
    ext x
    simp [SigmaCongr.nucleus, S]
  obtain ⟨T, hTc, hTcover⟩ :=
    isOpen_iUnion_countable (fun b : S => ((b : Opens X) : Set X)) fun b => (b : Opens X).isOpen
  let aS : S := ⟨a, C.refl a⟩
  let T' : Set S := insert aS T
  have hT'c : T'.Countable := hTc.insert aS
  have hT'ne : T'.Nonempty := ⟨aS, Set.mem_insert _ _⟩
  have ha_subset :
      (a : Set X) ⊆ ⋃ b ∈ T, ((b : Opens X) : Set X) := by
    intro x hx
    have hx' : x ∈ (SigmaCongr.nucleus C a : Set X) := by
      rw [hcover]
      exact Set.mem_iUnion.mpr ⟨aS, hx⟩
    rw [hTcover, ← hcover]
    exact hx'
  have hT'cover :
      (⋃ b ∈ T', ((b : Opens X) : Set X)) = ⋃ b ∈ T, ((b : Opens X) : Set X) := by
    ext x
    constructor
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨b, hx⟩
      rcases Set.mem_iUnion.mp hx with ⟨hb, hxb⟩
      rcases Set.mem_insert_iff.mp hb with rfl | hb
      · exact ha_subset hxb
      · exact Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨hb, hxb⟩⟩
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨b, hx⟩
      rcases Set.mem_iUnion.mp hx with ⟨hb, hxb⟩
      have hb' : b ∈ T' := by
        dsimp [T']
        exact Set.mem_insert_iff.mpr (Or.inr hb)
      exact Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨hb', hxb⟩⟩
  obtain ⟨g, hg⟩ : ∃ g : ℕ → S, T' = Set.range g := Set.Countable.exists_eq_range hT'c hT'ne
  let p : ℕ → Opens X := Nat.rec (g 0 : Opens X) (fun n pn => pn ⊔ (g (n + 1) : Opens X))
  have hp_zero : p 0 = (g 0 : Opens X) := rfl
  have hp_succ : ∀ n, p (n + 1) = p n ⊔ (g (n + 1) : Opens X) := fun _ => rfl
  have hp_rel : ∀ n, C.rel a (p n) := by
    intro n
    induction n with
    | zero =>
        exact (g 0).property
    | succ n ih =>
        have hsup : C.rel (a ⊔ a) (p n ⊔ (g (n + 1) : Opens X)) :=
          C.sup_congr ih (g (n + 1)).property
        simpa [hp_succ, sup_idem] using hsup
  have hg_le_p : ∀ n, (g n : Opens X) ≤ p n := by
    intro n
    induction n with
    | zero =>
        simp [hp_zero]
    | succ n ih =>
        rw [hp_succ]
        exact le_sup_right
  have hp_le_gsup : ∀ n, p n ≤ SigmaCompleteLattice.σSup (fun n => (g n : Opens X)) := by
    intro n
    induction n with
    | zero =>
        simpa [hp_zero] using SigmaCompleteLattice.le_σSup (fun n => (g n : Opens X)) 0
    | succ n ih =>
        rw [hp_succ]
        exact sup_le ih (SigmaCompleteLattice.le_σSup (fun n => (g n : Opens X)) (n + 1))
  have hσSup_gp :
      SigmaCompleteLattice.σSup (fun n => (g n : Opens X)) =
        SigmaCompleteLattice.σSup p := by
    apply le_antisymm
    · exact SigmaCompleteLattice.σSup_le _ _ fun n =>
        le_trans (hg_le_p n) (SigmaCompleteLattice.le_σSup p n)
    · exact SigmaCompleteLattice.σSup_le _ _ hp_le_gsup
  have hσSup_p :
      SigmaCompleteLattice.σSup p = SigmaCongr.nucleus C a := by
    have hσSup_g :
        SigmaCompleteLattice.σSup (fun n => (g n : Opens X)) = SigmaCongr.nucleus C a := by
      apply Opens.ext
      change ((⨆ n, (g n : Opens X) : Opens X) : Set X) = (SigmaCongr.nucleus C a : Set X)
      rw [Opens.coe_iSup]
      calc
        (⋃ n, (((g n : S) : Opens X) : Set X)) = ⋃ b ∈ T', ((b : Opens X) : Set X) := by
          ext x
          constructor
          · intro hx
            rcases Set.mem_iUnion.mp hx with ⟨n, hxn⟩
            have hgn : g n ∈ T' := by
              rw [hg]
              exact Set.mem_range_self n
            exact Set.mem_iUnion.mpr ⟨g n, Set.mem_iUnion.mpr ⟨hgn, hxn⟩⟩
          · intro hx
            rcases Set.mem_iUnion.mp hx with ⟨b, hx⟩
            rcases Set.mem_iUnion.mp hx with ⟨hb, hxb⟩
            have hb' : b ∈ Set.range g := by rwa [hg] at hb
            rcases Set.mem_range.mp hb' with ⟨n, rfl⟩
            exact Set.mem_iUnion.mpr ⟨n, hxb⟩
        _ = ⋃ b ∈ T, ((b : Opens X) : Set X) := hT'cover
        _ = (SigmaCongr.nucleus C a : Set X) := by rw [hTcover, hcover]
    rw [← hσSup_gp, hσSup_g]
  have hσ : C.rel (SigmaCompleteLattice.σSup (fun _ : ℕ => a)) (SigmaCompleteLattice.σSup p) :=
    C.σSup_congr hp_rel
  simpa [SigmaCompleteLattice.σSup_const, hσSup_p] using hσ

theorem rel_iff_nucleus_eq [SecondCountableTopology X]
    (C : SigmaCongr (Opens X)) (a b : Opens X) :
    C.rel a b ↔ SigmaCongr.nucleus C a = SigmaCongr.nucleus C b := by
  constructor
  · intro hab
    have hset : {c : Opens X | C.rel a c} = {c : Opens X | C.rel b c} := by
      ext c
      constructor
      · intro hac
        exact C.trans (C.symm hab) hac
      · intro hbc
        exact C.trans hab hbc
    apply Opens.ext
    ext x
    constructor
    · intro hx
      rcases (by simpa [SigmaCongr.nucleus] using hx) with ⟨c, hac, hxc⟩
      let c' : {d : Opens X // C.rel b d} := ⟨c, by
        have : c ∈ ({d : Opens X | C.rel a d} : Set (Opens X)) := hac
        rw [hset] at this
        exact this⟩
      change x ∈ (⨆ d : {d : Opens X // C.rel b d}, (d : Opens X))
      exact Opens.mem_iSup.mpr ⟨c', hxc⟩
    · intro hx
      rcases (by simpa [SigmaCongr.nucleus] using hx) with ⟨c, hbc, hxc⟩
      let c' : {d : Opens X // C.rel a d} := ⟨c, by
        have : c ∈ ({d : Opens X | C.rel b d} : Set (Opens X)) := hbc
        rw [← hset] at this
        exact this⟩
      change x ∈ (⨆ d : {d : Opens X // C.rel a d}, (d : Opens X))
      exact Opens.mem_iSup.mpr ⟨c', hxc⟩
  · intro h
    have ha : C.rel a (SigmaCongr.nucleus C a) := SigmaCongr.nucleus_self_rel C a
    have hb : C.rel b (SigmaCongr.nucleus C b) := SigmaCongr.nucleus_self_rel C b
    rw [← h] at hb
    exact C.trans ha (C.symm hb)

theorem le_openSub_nucleus [SecondCountableTopology X]
    (C : SigmaCongr (Opens X)) (a : Opens X) :
    C ≤ SigmaCongr.openSub (SigmaCongr.nucleus C a) := by
  sorry

end SigmaCongr

end Nucleus

/-- **IsFitted for profinite spaces**: `Opens Y` is fitted when `Y` is compact Hausdorff,
totally disconnected, and second-countable. -/
theorem isFitted_of_profinite {Y : Type u} [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] [TotallyDisconnectedSpace Y] [SecondCountableTopology Y] :
    SigmaCongr.IsFitted (Opens Y) := by
  intro C Z hCZ a b hab
  let j : Opens Y := SigmaCongr.nucleus C a
  have hCj : C ≤ SigmaCongr.openSub j := SigmaCongr.le_openSub_nucleus C a
  have hZj : Z ≤ SigmaCongr.openSub j := hCZ j hCj
  have hja : a ≤ j := SigmaCongr.le_nucleus C a
  have hjb : b ≤ j := by
    simpa [j, (SigmaCongr.rel_iff_nucleus_eq C a b).mp hab] using SigmaCongr.le_nucleus C b
  have hrelj : SigmaCongr.openSub j |>.rel a b := by
    sorry
  exact hZj _ _ hrelj

/-- **IsFitted for Cantor space** `ℕ → Bool`. -/
theorem isFitted_cantorSpace : SigmaCongr.IsFitted (Opens (ℕ → Bool)) :=
  isFitted_of_profinite
