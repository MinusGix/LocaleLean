/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.SigmaSublocale.LimitOpens

/-! # The filter disappears from the lattice of regions

Splitting along the open formed by all ordinary rows leaves exactly
one copy of the original σ-locale on the closed complement. This is
true for every filter, even the improper one.
-/

namespace LimitOpens
open SigmaSublocale Filter
variable {X : Type*} [SigmaFrame X] (F : Filter ℕ)

def regions : SigmaSublocale X × SigmaSublocale (RowOpens X) ≃o
    SigmaSublocale (LimitOpens F X) := (rule F X).regions

theorem regions_open (a : LimitOpens F X) :
    regions F (openSub (tip a),openSub (rows a)) = openSub a :=
  (rule F X).regions_open a

end LimitOpens
