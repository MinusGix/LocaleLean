/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Measure.ZeroOne
import LocaleLean.Regularity
import Mathlib.Dynamics.Ergodic.AddCircle

/-! # Multiplication on the circle

Multiplication by `n ≥ 2` on the circle is ergodic. It has many invariant
closed sets, such as the points whose expansion in base `n` avoids a
digit. Every sublocale it maps into itself is null or contains the random
part of the circle.
-/

open TopologicalSpace MeasureTheory SigmaSublocale SigmaValuation

namespace UnitAddCircle

/-- The map `x ↦ n x` on the circle. -/
def times (n : ℕ) : C(UnitAddCircle, UnitAddCircle) := ⟨(n • ·), continuous_nsmul n⟩

theorem times_zero_one {n : ℕ} (hn : 1 < n) {Z : SigmaSublocale (Opens UnitAddCircle)}
    (inv : Z ≤ pullback (comapHom (times n)) Z) :
    (ofMeasure (volume : Measure UnitAddCircle)).outerSub Z = 0 ∨ aeSub volume ≤ Z :=
  outerSub_eq_zero_or_aeSub_le volume RegularFitted.isFitted_opens
    (f := times n) (AddCircle.ergodic_nsmul hn) inv

end UnitAddCircle
