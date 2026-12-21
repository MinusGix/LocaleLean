/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PairedWitnesses
import LocaleLean.Integration.RareTests

/-! # Splitting below a decreasing sequence of open bounds

As long as a common bound K is rare at each factor, one may shrink
a neighbourhood of K to preserve any one failed containment test.
A new demand within K can be imposed before splitting.
-/

open Order SigmaCompleteLattice SigmaValuation SigmaSublocale LocaleLean.Integration
noncomputable section
namespace SigmaValuation.RegularAvoidance
variable {X : Type*} [SigmaFrame X]
  (g : ClopenGenerated X) (b : SigmaFrame.HasCountableBasis X)
  {Y K : SigmaSublocale X} {u v w z : X}
local notation "L" => SigmaSublocale X
local notation "D" => (fun u : X => clearCongr (SigmaIdeal.principal u))
namespace Fusion
variable {T R : SigmaSublocale X}

structure Node (Y K : L) where
  lo : X
  hi : X
  inside : lo ≤ hi
  clear : D lo ≤ Y
  bound : K ≤ openSub hi
  proper : hi ≠ ⊤

include g in
theorem start (r : RareAt R K) (s : Y ≤ R) (h : D u ≤ Y) (n : u ≠ ⊤) :
    ∃ a : Node Y K, a.lo = u := by
  obtain ⟨w,l,m⟩ : ∃ w, K ⊔ openSub u ≤ openSub w ∧ w ≠ ⊤ := by
    by_contra! a
    have t := Conditioning.fitted_of_clopens g (K ⊔ openSub u) R
      (fun v k => by rw [a v k,openSub_top]; exact le_top)
    exact n (top_unique ((clear_open_iff _ _).mp (h.trans (s.trans (r _ t))) ⊤ inf_le_right))
  exact ⟨⟨u,w,openSub_le_openSub_iff.mp (le_sup_right.trans l),h,
    le_sup_left.trans l,m⟩,rfl⟩

include g in
theorem tighten (a : Node Y K) (r : RareAt R K) (x : X) :
    ∃ w ≤ a.hi, a.lo ≤ w ∧ K ≤ openSub w ∧
      (R ⊓ openSub x ≤ openSub w → R ⊓ openSub x ≤ openSub a.lo) := by
  by_cases h : R ⊓ openSub x ≤ openSub a.lo
  · exact ⟨_,le_rfl,a.inside,a.bound,fun _ => h⟩
  obtain ⟨v,t,s⟩ : ∃ v, K ⊔ openSub a.lo ≤ openSub v ∧ ¬ R ⊓ openSub x ≤ openSub v := by
    by_contra! k
    exact h (r.cut (basis_regions X) ⟨_,openSub_isCompl_closedSub x⟩ _
      (Conditioning.fitted_of_clopens g _ _ k))
  refine ⟨a.hi ⊓ v,inf_le_left,le_inf a.inside (openSub_le_openSub_iff.mp
    (le_sup_right.trans t)),?_,fun k => (s (k.trans (openSub_mono inf_le_right))).elim⟩
  rw [openSub_inf]
  exact le_inf a.bound (le_sup_left.trans t)

/-- One round of the construction. -/
structure Step (a : Node Y K) (R : L) (x : X) (T : L) (m : Bool → Node Y K) : Prop where
  up : ∀ i, a.lo ≤ (m i).lo
  down : ∀ i, (m i).hi ≤ a.hi
  keep : ∀ i, R ⊓ openSub x ≤ openSub (m i).hi → R ⊓ openSub x ≤ openSub a.lo
  cover : ∀ i, T ≤ openSub (m i).lo
  divide : K ≤ openSub (m false).lo ⊔ openSub (m true).lo

include g b in
theorem branch (a : Node Y K) (r : RareAt R K) (x : X) (d : RareAt Y T) (l : T ≤ K) :
    ∃ m, Step a R x T m := by
  obtain ⟨w,k,u,t,h⟩ := tighten g a r x
  obtain ⟨v,i,j,p,s⟩ := shrink_preserving ((rareAt_iff_noCut (basis_regions X)).mp d) g b
    a.clear u (l.trans t)
  obtain ⟨y,z,e,q,c,f⟩ := paired g b p j
  have n : w ≠ ⊤ := fun eq => a.proper (top_unique (eq.ge.trans k))
  let m : Bool → Node Y K
    | false => ⟨y,w,le_sup_left.trans e.le,c,t,n⟩
    | true => ⟨z,w,le_sup_right.trans e.le,f,t,n⟩
  have o : ∀ i, v ≤ (m i).lo := fun
    | false => q.ge.trans inf_le_left
    | true => q.ge.trans inf_le_right
  exact ⟨m,fun j => i.trans (o j),fun | false => k | true => k,
    fun | false => h | true => h,fun j => s.trans (openSub_mono (o j)),
    t.trans (by rw [← e,openSub_sup])⟩

end Fusion

end SigmaValuation.RegularAvoidance
end
