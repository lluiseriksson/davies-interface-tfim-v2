# Verification Summary — ARR-2026-79JR2RMHHP93RVAD v2

- **Lean 4.36.0 standalone formalization (`lean/DaviesInterfaceLemmas.lean`):**
  - Toolchain: `leanprover/lean4:v4.36.0`, zero Mathlib, `-DwarningAsError=true`.
  - Audited endpoints (`lean/AuditAxioms.lean`): **39 theorems** (3 rational/matrix core lemmas + 36 domain & concrete counterexample theorems).
  - Status: `0 sorry`, `0 warnings`, `0 native_decide`, all axioms strictly within `[propext, Classical.choice, Quot.sound]`.
- **AST-audited zero-float exact Python/SymPy suite (`src/exact_verify.py`):**
  - `python src/ast_zero_float_audit.py`: PASS (`0` floating-point constructs in `src/exact_verify.py` and `tests/test_exact_verify.py`).
  - `python src/exact_verify.py`: PASS (5/5 exact suites, outputs saved in `data/exact_tables.json`).
  - `pytest -W error -v`: PASS (`6 passed`).
- **Finite-size TFIM ED diagnostics (`scripts/generate_figures.py`):**
  - Parity-blocked exact diagonalization for open-chain TFIM (`N in {4, 6, 8, 10, 12}`, `J = 1.0, h = 1.5, beta in {0.5, 1.0}`), generating `data/tfim_ed_diagnostics.json`, `figures/fig1_tfim_witness_sweep.pdf`, and `figures/fig2_bohr_and_kms_bkm.pdf`.
