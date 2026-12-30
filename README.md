# PC-13409: a nucleon–pion threshold inside the domain kept by the Nππ cutoff

- `note.md`: statement and proofs.
- `lean/`: kinematics in Lean 4.33.1 with Mathlib v4.33.1. `cd lean && lake exe cache get && lake build`.
- `scripts/` (Python 3 with numpy and scipy, seconds each):
  - `check_path.py`: path from physical momenta to the singularity, with explicit four-vectors.
  - `domain.py`: σ*, τ* and random tests of the bound.
  - `projection.py`: S-wave projection.
  - `pole.py`: distance to the tree-level pole on the restricted domain.
  - `vertex.py`: the vertex of section 2 at the singular point, at tree level in chiral perturbation theory.

Text: CC BY 4.0. Code: Apache-2.0. Prepared with AI assistance (Claude Code).
