---
name: Manuell congruence frames paper
description: Graham Manuell's thesis on congruence frames of κ-frames — key reference for resolving pullback_sup and extending locale theory
type: project
---

`docs/manuell_congruence_frames.pdf` — *Congruence frames of frames and κ-frames* (Manuell, 2015, arXiv:2201.08897). 55-page MSc thesis, University of Cape Town.

**Why it matters:** The core result (Cor 2.52) proves the congruence lattice of a κ-frame is itself a **frame**, even when the κ-frame isn't. This gives Heyting implication on `SigmaCongr α` without needing it on `α`. Resolves the `pullback_sup` sorry without fittedness.

**Key results for LocaleLean:**
- §2.5: Principal congruence decomposition `⟨(a,b)⟩ = ∇_b ∧ Δ_a` (closed ∧ open)
- §2.7: Congruence lattice inherits κ-frame structure → `SigmaCongr` is a σ-frame
- Cor 2.52: Congruence lattice is a frame → Heyting implication on sublocales
- §3.6: Which morphisms lift to congruence frame homs

**Formalization priority:** Ch 2 (§2.1-2.7) is the highest-impact extension for locale theory infrastructure. Self-contained, maps onto existing `SigmaCongr` infrastructure.

**Obstacle for closed congruences:** `∇_b` (closed congruence, `x ⊔ b = y ⊔ b`) is NOT a σ-congruence because `⊔` doesn't distribute over `σSup` in σ-frames. Manuell handles this at the κ-frame level. Need to understand how this generalizes.

**How to apply:** Once `Frame (SigmaCongr α)` is established, `pullback_sup` follows from the frame distributivity law in the congruence lattice, no fittedness needed.
