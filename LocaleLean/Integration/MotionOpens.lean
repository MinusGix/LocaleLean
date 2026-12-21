/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CoinMotion

/-! # Recognizing coin opens from the action on regions

Just the order, the allowed actions, and their values are used. The
input can be all price-preserving endomorphisms or only the involutions.
-/

namespace Order
variable {L M : Type*} [CompleteLattice L] [CompleteLattice M]

/-- Countable unions of moved parts of allowed involutions. -/
def MotionOpens (S : Set (L → L)) : Set L :=
  {D | ∃ A : ℕ → L, D = (⨆ n, A n) ∧
    ∀ n, ∃ F ∈ S, Function.Involutive F ∧ Moved F (A n)}

theorem MotionOpens.map {S : Set (L → L)} {T : Set (M → M)} {D : L} (e : L ≃o M)
    (a : ∀ F ∈ S, ∃ G ∈ T, ∀ x, G (e x) = e (F x))
    (k : D ∈ MotionOpens S) : e D ∈ MotionOpens T := by
  obtain ⟨A,rfl,r⟩ := k
  refine ⟨_,e.map_iSup A,fun n => ?_⟩
  obtain ⟨F,s,t,p⟩ := r n
  obtain ⟨G,b,h⟩ := a F s
  refine ⟨G,b,fun y => ?_,(moved_map_iff e h).mpr p⟩
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [h,h,t]

end Order

open Order SigmaValuation SigmaSublocale SigmaCompleteLattice LocaleLean.Integration
noncomputable section
namespace CantorSpace.NullPieces
open NoAlarm Toggle
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale X
local notation "μ" => randomValuation

theorem prefix_moved {n : ℕ} (w : Fin n → Bool) :
    ∃ F : L → L, FairMotion F ∧ Function.Involutive F ∧
      Moved F (openSub (randomMap (prefixCylinder w).elt)) :=
  clopen_moved ((prefixCylinder w).map randomMap) (Set.singleton_nonempty n)
    (fixed_prefix {n} w fun _ k => Nat.ne_of_lt k)

theorem motion_opens {S : Set (L → L)} (only : ∀ F ∈ S, FairMotion F)
    (all : ∀ F, FairMotion F → Function.Involutive F → F ∈ S) :
    MotionOpens S = Set.range openSub := by
  ext D
  constructor
  · rintro ⟨A,rfl,r⟩
    have k (n : ℕ) : A n ∈ Set.range openSub := by
      obtain ⟨F,m,_,p⟩ := r n
      exact (only F m).open_region p
    choose x h using k
    refine ⟨σSup x,?_⟩
    rw [openSub_σSup,SigmaSublocale.iSup_eq_sSup]
    exact iSup_congr h
  rintro ⟨u,rfl⟩
  obtain ⟨C,rfl,p⟩ := random_prefix_cover u
  refine ⟨fun i => openSub (C i).elt,?_,fun i => ?_⟩
  · rw [openSub_σSup,SigmaSublocale.iSup_eq_sSup]
    rfl
  have r : ∃ F : L → L, FairMotion F ∧ Function.Involutive F ∧
      Moved F (openSub (C i).elt) := by
    rcases p i with z | ⟨n,w,e⟩
    · rw [z]
      exact clopen_moved ⊥ (Set.singleton_nonempty 0) (flip {0}).map_bot
    rw [e]
    exact prefix_moved w
  obtain ⟨F,h,t,m⟩ := r
  exact ⟨F,all _ h t,t,m⟩

theorem from_motion : MotionOpens {F | FairMotion F} = Set.range openSub :=
  motion_opens (fun _ m => m) (fun _ m _ => m)

end CantorSpace.NullPieces
end
