# LocaleLean

## Project Goal

Formalize Locale theory in Lean 4 (with Mathlib), culminating in a proof of the logic described in *Measure, Randomness, and Sublocales* by Alex Simpson, and likely extending beyond that.

Constructivity is preferred throughout — avoid classical axioms (choice, LEM, propositional extensionality) where possible.

## Reference Texts

- `docs/mrs.pdf` — *Measure, Randomness, and Sublocales* (Alex Simpson). Primary target.
- `docs/StoneSpaces.pdf` — *Stone Spaces* (Peter Johnstone). Classical reference on frames/locales.
- `docs/FramesAndLocales.pdf` — *Frames and Locales* (Picado & Pultr). Modern treatment of pointfree topology.

## Build

- Lean 4 project managed by Lake.
- Depends on Mathlib (`v4.27.0-rc1`).
- Build: `lake build`

## External AI Assistants

- **Codex / ChatGPT**: Good for targeted proof work — critiquing proof strategies, chunking through tedious/painful proofs. Less reliable for overall architecture decisions. ChatGPT research mode is useful for literature overviews of key results.
- **Claude**: Architecture, planning, code structure, broader formalization strategy.

## Roadmap

See `ROADMAP.md` for the full development plan, tracking what needs to be formalized
and in what order, organized by concept area following Simpson's MRS paper structure.

## Conventions

- Prefer constructive proofs.
- Follow Mathlib naming and style conventions where applicable.
- `relaxedAutoImplicit = true` — auto implicits are enabled for cleaner signatures.
