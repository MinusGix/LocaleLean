/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ComplementLifting

/-! # Lifting coframe maps through a top-reflecting map

The sole obstruction is on complemented elements. For each partial
sum of a genuine partition use its given lift. It gives the least
upper bound of the lifted summands since order on complemented
elements is reflected. Partition soundness finishes the proof.
-/

open Order LocaleLean.Integration
noncomputable section
namespace Order.IsCoframeMap
variable {L M K : Type*} [Coframe L] [Coframe M] [Coframe K] {F : L → K} {G : M → K}
  (m : IsCoframeMap F) (n : IsCoframeMap G) (t : support G = ⊤)
  (b : ComplementedBasis L) (a : CountableMeetsAt (⊥ : L)) (s : PartitionSound M)

theorem clopens_injective (n : IsCoframeMap G) (t : support G = ⊤) :
    Function.Injective n.clopens := fun _ _ k =>
  le_antisymm ((n.reflects_clopens t _ _).mp k.le) ((n.reflects_clopens t _ _).mp k.ge)

section
variable (g : Clopen L → Clopen M) (h : ∀ c, G (g c).elt = F c.elt)
include h m n t

theorem lift_bot : g ⊥ = ⊥ :=
  n.clopens_injective t (Clopen.ext (by rw [clopens_elt,h,clopens_elt,
    Clopen.coe_bot,Clopen.coe_bot,m.map_bot,n.map_bot]))

theorem lift_top : g ⊤ = ⊤ :=
  n.clopens_injective t (Clopen.ext (by rw [clopens_elt,h,clopens_elt,
    Clopen.coe_top,Clopen.coe_top,m.map_top,n.map_top]))

theorem lift_inf (x y) : g (x ⊓ y) = g x ⊓ g y := by
  apply n.clopens_injective t
  apply Clopen.ext
  change G (g _).elt = G ((g x).elt ⊓ (g y).elt)
  rw [h,n.map_inf,h,h]
  exact m.map_inf _ _

theorem lift_sup (x y) : g (x ⊔ y) = g x ⊔ g y := by
  apply n.clopens_injective t
  apply Clopen.ext
  change G (g _).elt = G ((g x).elt ⊔ (g y).elt)
  rw [h,n.map_sup,h,h]
  exact m.map_sup _ _

def liftBoolean (m : IsCoframeMap F) (n : IsCoframeMap G) (t : support G = ⊤)
    (h : ∀ c, G (g c).elt = F c.elt) : BoundedLatticeHom (Clopen L) (Clopen M) where
  toFun := g
  map_inf' := lift_inf m n t g h
  map_sup' := lift_sup m n t g h
  map_bot' := lift_bot m n t g h
  map_top' := lift_top m n t g h

end

section
variable (u : BoundedLatticeHom (Clopen L) (Clopen M))
  (h : ∀ c, G (u c).elt = F c.elt)
include m n t h

theorem lift_bound {f : ℕ → Clopen L} {v : Clopen L} {S : Set ℕ}
    (k : ∀ Y, Y ≤ v.compl ↔ ∀ i ∈ S, Y ≤ (f i).compl)
    (w : Clopen M) (l : ∀ i ∈ S, u (f i) ≤ w) : u v ≤ w := by
  have eq : v.compl = ⨅ i : S, (f i).compl :=
    le_antisymm (le_iInf fun i => (k _).mp le_rfl i i.property)
      ((k _).mpr fun i p => iInf_le _ (⟨i,p⟩ : S))
  have y (x : Clopen L) : G (u x).compl = F x.compl :=
    (n.isCompl (u x).isCompl').right_unique (by rw [h]; exact m.isCompl x.isCompl')
  apply (n.reflects_clopens t _ _).mp
  apply compl_le_compl_iff_le.mp
  change G w.compl ≤ G (u v).compl
  rw [y,eq,m.map_iInf]
  apply le_iInf
  intro i
  rw [← y]
  exact n.mono (show wᶜ ≤ (u (f i))ᶜ from compl_le_compl (l i i.property))

include s in
theorem lift_respects : RespectsCovers u := by
  intro f v d k
  apply s
  refine ⟨fun i j r => (d r).map u,⟨?_,?_⟩,fun S => ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact OrderHomClass.mono u (k.le i)
  · intro w l
    exact lift_bound m n t u h (f := f) (S := Set.univ) (by simpa [RegionsCover] using k) w
      (fun i _ => l (Set.mem_range_self i))
  obtain ⟨z,r⟩ := k.restrict d S
  refine ⟨u z,?_,fun w l => lift_bound m n t u h r w (fun i p => l ⟨i,p,rfl⟩)⟩
  rintro _ ⟨i,p,rfl⟩
  exact OrderHomClass.mono u
    (compl_le_compl_iff_le.mp (show z.compl ≤ (f i).compl from (r _).mp le_rfl _ p))

end

include n t b in
theorem lift_unique {H J : L → M} (w : IsCoframeMap H) (k : IsCoframeMap J)
    (e : G ∘ H = G ∘ J) : H = J :=
  clopen_ext b w k fun c =>
    congrArg Clopen.elt (n.clopens_injective t (a₁ := w.clopens c) (a₂ := k.clopens c)
      (Clopen.ext (congrFun e c.elt)))

include m n t b a s in
theorem through_iff :
    (∃! H : L → M, IsCoframeMap H ∧ G ∘ H = F) ↔
      ∀ c : Clopen L, ∃ d : Clopen M, G d.elt = F c.elt := by
  refine ⟨?_,fun p => ?_⟩
  · rintro ⟨H,⟨k,rfl⟩,_⟩ c
    exact ⟨k.clopens c,rfl⟩
  choose g h using p
  let u := liftBoolean g m n t h
  have k := (lift_respects m n t s u h).coframe b a
  have q : G ∘ onCoframe u = F := clopen_ext b (k.comp n) m (fun c => by
    rw [Function.comp_apply,onCoframe_elt]; exact h c)
  exact ⟨_,⟨k,q⟩,fun _ y => lift_unique n t b y.1 k (y.2.trans q.symm)⟩

include m n t b a s in
theorem through (o : Function.Surjective G) (r : ReflectsBoundaries G) :
    ∃! H : L → M, IsCoframeMap H ∧ G ∘ H = F := by
  apply (through_iff m n t b a s).mpr
  intro c
  obtain ⟨d,e⟩ := n.onto_clopens o t r (m.clopens c)
  exact ⟨d,congrArg Clopen.elt e⟩

end Order.IsCoframeMap
end
