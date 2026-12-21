/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.DecisionBoundary
import LocaleLean.Integration.SplitDecisions

/-! # Generating additional decisions by a split -/

open Order LocaleLean.Integration
noncomputable section
namespace Order
variable {L M : Type*} [Coframe L] [Coframe M] {A B : L} {F : L → M}
namespace IntervalWitness
variable {D E H : Set (Clopen M)} (e : Set.Icc A ⊤ ≃o M)

/-- Choose one of two existing decisions on each side of a third.
In a family containing zero and one this is precisely Boolean closure. -/
def ClosedUnderCases (D : Set (Clopen M)) : Prop :=
  ∀ c ∈ D, ∀ x ∈ D, ∀ y ∈ D, x ⊓ c ⊔ y ⊓ cᶜ ∈ D

def Generates (D E : Set (Clopen M)) : Prop :=
  D ⊆ E ∧ ClosedUnderCases E ∧ ∀ H, ClosedUnderCases H → D ⊆ H → E ⊆ H

theorem Generates.unique (h : Generates D E) (k : Generates D H) : E = H :=
  Set.Subset.antisymm (h.2.2 H k.2.1 k.1) (k.2.2 E h.2.1 h.1)

theorem cases_closed : ClosedUnderCases (decisions e) := by
  rintro _ ⟨d,rfl⟩ _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  let g := (coframe le_top e).clopenHom
  exact ⟨x ⊓ d ⊔ y ⊓ dᶜ,show g _ = g x ⊓ g d ⊔ g y ⊓ (g d)ᶜ by
    rw [map_sup,map_inf,map_inf,map_compl']⟩

theorem generates_of_mem {c : Clopen M} (k : c ∈ decisions e) :
    Generates (insert c (decisions e)) (decisions e) :=
  ⟨Set.insert_subset k Set.Subset.rfl,cases_closed e,fun _ _ v =>
    (Set.subset_insert _ _).trans v⟩

variable {N : Type*} [Coframe N] {R S : L} {U V : N}
  (i : Set.Iic R ≃o Set.Iic U) (j : Set.Iic S ≃o Set.Iic V) (h : IsCompl U V)
  (b : ComplementedBasis L) (a : CountableMeetsAt (⊥ : L))
open Order.Separate
local notation "F" => Separate.split i j

include h b a in
theorem generates_split (l : R ⊓ S ≤ A) (w : Set.Icc (F A) ⊤ ≃o M)
    (k : ∀ x : L, quotient le_top w (F x) = quotient le_top e x)
    {c : Clopen M} (v : quotient le_top e R = c.elt) :
    Generates (insert c (decisions e)) (decisions w) := by
  have r : quotient le_top w U = c.elt := by
    rw [← v,← k]
    apply congrArg w
    apply Subtype.ext
    simp only [intervalProjection,inf_top_eq]
    exact (first_side i j l).symm
  have z : quotient le_top w V = c.compl :=
    ((coframe le_top w).isCompl h).right_unique (by rw [r]; exact c.isCompl')
  refine ⟨Set.insert_subset ⟨⟨_,_,h⟩,Clopen.ext r⟩ ?_,cases_closed w,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨(Separate.coframe i j h).clopens x,Clopen.ext (k x.elt)⟩
  rintro H m d _ ⟨y,rfl⟩
  obtain ⟨u,t,q⟩ := two_decisions i j h b a y
  have mem (x : Clopen L) : (coframe le_top e).clopens x ∈ H :=
    d (Set.mem_insert_of_mem _ (Set.mem_range_self _))
  have eq : (coframe le_top w).clopens y =
      (coframe le_top e).clopens u ⊓ c ⊔ (coframe le_top e).clopens t ⊓ cᶜ := by
    apply Clopen.ext
    change quotient le_top w y.elt =
      quotient le_top e u.elt ⊓ c.elt ⊔ quotient le_top e t.elt ⊓ c.compl
    rw [q,(coframe le_top w).map_sup,(coframe le_top w).map_inf,
      (coframe le_top w).map_inf,k,k,r,z]
  exact eq.symm ▸ m c (d (Set.mem_insert _ _)) _ (mem u) _ (mem t)

end IntervalWitness
end Order
end
