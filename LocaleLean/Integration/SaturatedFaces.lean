/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CountableFaces

/-! # Zero sets are exactly the saturated faces closed under countable mixtures

In any nonempty family closed under mixtures one can choose a law
with exactly its common observable zeros. Consequently, for an affine
map, preservation of the observable zero equivalence already guarantees
that the inverse image of every observable zero set is observable.
-/

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice NullMixtures
noncomputable section


namespace NullMixtures
variable {D E : Type*} {m : D → D → D} {n : E → E → E}
  {R : D → D → Prop} {T : E → E → Prop}

def Saturated (R : D → D → Prop) (Z : Set D) := ∀ p q, R p q → p ∈ Z → q ∈ Z

def ClosedMixtures (m : D → D → D) (Z : Set D) :=
  (∀ p ∈ Z, ∀ q ∈ Z, m p q ∈ Z) ∧ (∀ p r, Chain m p r → (∀ i, p i ∈ Z) → r 0 ∈ Z)

theorem CountableFace.closed {Z : Set D} (k : CountableFace m Z) : ClosedMixtures m Z :=
  ⟨fun p u q v => (k.split p q).mpr ⟨u,v⟩,k.limit⟩

end NullMixtures

namespace ProbabilityLaw
variable {L M : Type*} [SigmaCompleteLattice L] [SigmaCompleteLattice M]
  {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
  {i : X → L} {j : Y → M}
  {R : ProbabilityLaw L → ProbabilityLaw L → Prop}
  {T : ProbabilityLaw M → ProbabilityLaw M → Prop}
  {F : ProbabilityLaw L → ProbabilityLaw M}

namespace Model
variable (a : Model i R) (b : Model j T) (μ : SigmaValuation X) (faith : Random.IsFaithful μ)
  {W : Set (ProbabilityLaw L)}
include a

theorem saturated (x : X) : Saturated R (zeroSet (i x)) :=
  fun p q h => ((a.relation p q).mp h x).mp

theorem of_family (m : W ∈ family mix R) : CountableFace mix W ∧ Saturated R W := by
  obtain ⟨x,rfl⟩ := (Set.ext_iff.mp a.represents.image W).mpr m
  exact ⟨zero_face _,a.saturated _⟩

theorem realized (p : ProbabilityLaw L) : ∃ x : X, ∀ y, p (i y) = 0 ↔ y ≤ x := by
  obtain ⟨x,e⟩ := (Set.ext_iff.mp a.represents.image (cone mix R p)).mpr
    (Or.inr (Set.mem_range_self p))
  have k : p ∈ cone mix R p := (a.relation p _).mpr fun y => by simp [mix_zero]
  refine ⟨x,fun y => ?_⟩
  rw [a.represents.le_iff,e]
  refine ⟨fun z q u => ?_,fun z => z k⟩
  exact ((mix_zero p q _).mp (((a.relation p _).mp u y).mp z)).2

include faith

/-- The intersection of the observable zero ideals occurs within the
family itself. The selection argument uses just one strictly increasing
function on the logic. -/
theorem common (closed : ClosedMixtures mix W) (ne : W.Nonempty) :
    ∃ p ∈ W, ∀ x, p (i x) = 0 ↔ ∀ q ∈ W, q (i x) = 0 := by
  choose z e using a.realized
  let V := (μ ∘ z) '' W
  obtain ⟨u,_,l,t⟩ := exists_seq_tendsto_sInf (ne.image (μ ∘ z)) (OrderBot.bddBelow V)
  choose q m r using t
  let p := series q 0
  have k : p ∈ W := closed.2 _ _ (series_chain q) m
  have b : μ (z p) ≤ sInf V := by
    apply ge_of_tendsto' l
    intro n
    rw [← r n]
    exact μ.mono ((e _ _).mp ((series_zero q _).mp ((e p _).mpr le_rfl) n))
  refine ⟨p,k,fun x => ⟨fun v s w => ?_,fun h => h p k⟩⟩
  have c := closed.1 p k s w
  obtain ⟨a₁,a₂⟩ := (mix_zero p s _).mp ((e (mix p s) _).mpr le_rfl)
  have le := (e p _).mp a₁
  have eq := faith _ _ le (le_antisymm (μ.mono le)
    (b.trans (sInf_le (Set.mem_image_of_mem (μ ∘ z) c))))
  exact (e s _).mpr (((e p _).mp v).trans (eq.ge.trans ((e s _).mp a₂)))

theorem family_iff_face :
    W ∈ family mix R ↔ CountableFace mix W ∧ Saturated R W := by
  refine ⟨a.of_family,fun ⟨c,s⟩ => ?_⟩
  rcases W.eq_empty_or_nonempty with rfl|ne
  · exact Or.inl rfl
  obtain ⟨p,m,h⟩ := a.common μ faith c.closed ne
  refine Or.inr ⟨p,Set.ext fun q => ⟨fun k => (c.split p q).mp (s p _ k m) |>.2,
    fun k => (a.relation _ _).mpr fun x => ?_⟩⟩
  rw [mix_zero]
  exact ⟨fun t => ⟨t,(h x).mp t q k⟩,And.left⟩

include b

theorem pre_iff_relation (aff : ∀ p q, F (mix p q) = mix (F p) (F q)) :
    (∀ W ∈ family mix T, F ⁻¹' W ∈ family mix R) ↔
      ∀ p q, R p q → T (F p) (F q) := by
  constructor
  · intro k p q r
    apply (b.relation _ _).mpr
    intro y
    have s := (a.of_family (k _ (b.test y))).2
    exact ⟨s p q r,s q p ((a.relation q p).mpr fun x => ((a.relation _ _).mp r x).symm)⟩
  intro k W w
  obtain ⟨c,s⟩ := b.of_family w
  exact (a.family_iff_face μ faith).mpr ⟨c.pre aff,fun p q r => s _ _ (k p q r)⟩

end Model

end ProbabilityLaw
end
