# Finite-Dimensional Davies Interface Lemmas (ARR-2026-79JR2RMHHP93RVAD v2)

Canonical AIRR.SCIENCE record: <https://airr.science/papers/ARR-2026-79JR2RMHHP93RVAD/>

Self-contained Version 2 upgrade of `ARR-2026-79JR2RMHHP93RVAD`, establishing:
1. **Exact Weighted Commutator Dirichlet Identity** for finite-dimensional Davies generators under globally consistent lowering Bohr operators and KMS detailed balance (`gamma(-w) = exp(-beta*w) * gamma(w)`), valid for all operators `O` (Hermitian or non-Hermitian), plus exact Lamb-shift vanishing and explicit one-qubit counterexamples to Version 1's unweighted, sign-mismatched, and wrong-exponent formulas.
2. **Sharp KMS Multiplication Bound** `||X O||_{2,sigma} <= c_sigma ||X||_infty ||O||_{2,sigma}` (`c_sigma = (lambda_max/lambda_min)^(1/4)`, saturated on one qubit), contrasted with a `lambda_min`-free global Bohr commutator bound `4 cosh^2(beta*w/4) ||S(w)||_infty^2 ||O||_{2,sigma}^2`.
3. **Repaired Spatial-Tail Envelope Suppression** retiring Version 1's flawed positivity-pinning Lemma 4.6 (refuted explicitly on two-site TFIM models at `J=1, h=3/2` and `J=3, h=2`) and proving the exact spatial-tail commutator reduction in three lines.
4. **Self-Contained BKM Linearization & Exact KMS-BKM Coherence-Rate Bridge** proving Bohr-sector invariance `L(X_nu) subseteq X_nu`, exact single-sector cancellation `Gamma_eff(X) = 2 E_sigma(O) / ||O||_{2,sigma}^2` for every `nu > 0`, and two-sided `phi(beta * Delta_max)` comparison across multi-sector perturbations, connecting operator bounds to coherence loss and (conditionally on <https://airr.science/papers/ARR-2025-76C3S3SSMP8HJ8NF/>) excess maintenance power.
5. **Machine-Checked Formalization & Zero-Float Verification**:
   - **Lean 4.36.0** (`lean/DaviesInterfaceLemmas.lean`, `lean/AuditAxioms.lean`): 39 audited theorems (3 core + 36 domain/counterexample), zero Mathlib, `-DwarningAsError=true`, `0 sorry`, `0 warnings`, `0 native_decide`, axioms strictly within `[propext, Classical.choice, Quot.sound]`.
   - **AST-audited zero-float Python/SymPy** (`src/exact_verify.py`, `src/ast_zero_float_audit.py`, `tests/test_exact_verify.py`): 5 exact suites, 6/6 `pytest -W error`.
   - **Finite-size TFIM ED diagnostics** (`scripts/generate_figures.py`): parity-blocked exact diagonalization for `N in {4, 6, 8, 10, 12}`, `J = 1.0, h = 1.5, beta in {0.5, 1.0}`.

## Quick Verification

```bash
lake build && lake env lean -DwarningAsError=true lean/AuditAxioms.lean
python src/ast_zero_float_audit.py && python src/exact_verify.py && pytest -W error -v
python scripts/generate_figures.py
```

## License

MIT License (code, data, and manuscript); CC0-1.0 for metadata.
