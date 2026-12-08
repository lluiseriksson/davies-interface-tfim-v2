"""Zero-float pytest suite for ARR-2026-79JR2RMHHP93RVAD v2."""
from __future__ import annotations

import pathlib
import sys
from fractions import Fraction

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

import ast_zero_float_audit
import exact_verify


def test_ast_zero_float_clean():
    assert ast_zero_float_audit.main() == 0


def test_suite1_qubit_identities_and_counterexamples():
    res = exact_verify.verify_suite1_qubit()
    assert res["E_exact_O0"] == "1/17"
    assert res["E_v1_unweighted_O0"] == "1/8"
    assert res["rel_err_unweighted_O0"] == "9/8"
    assert res["E_wrong_sign_convention_neg"] == "-7/10"
    assert res["E_wrong_exp_plus_beta_w_over_2"] == "16/17"
    assert res["kms_mult_saturation_ratio_sq"] == "4"


def test_suite2_pythagorean_tfim_and_kms_bkm_bridge():
    res = exact_verify.verify_suite2_pythagorean_tfim()
    assert res["energies"] == ["-5", "-3", "3", "5"]
    assert res["active_bohr_freqs"] == ["-10", "-6", "0", "6", "10"]
    assert res["comm_near_S0_H_nonzero"] is True
    for nu in ["2", "6", "8", "10"]:
        assert res["bridge_results"][nu]["Gamma_eff"] == res["bridge_results"][nu]["2E_over_norm"]


def test_suite3_standard_tfim_2site_lemma46_refutation():
    res = exact_verify.verify_suite3_standard_tfim_2site()
    assert res["S_tail_bare_is_zero"] is True
    assert res["comm_S0_sigma1z_nonzero"] is True
    assert res["comm_S_high_sigma1z_nonzero"] is True


def test_suite4_degenerate_3qubit_multichannel():
    res = exact_verify.verify_suite4_degenerate_3qubit()
    assert res["degeneracies"] == [2, 4, 2]
    assert res["exact_match_multi_channel"] is True


def test_suite5_exact_scaling_tables():
    res = exact_verify.verify_suite5_norm_and_rational_tables()
    rows = res["scaling_rows"]
    assert len(rows) == 4
    assert Fraction(rows[3]["c_sigma"]) == Fraction(16, 1)
    assert Fraction(rows[3]["C_KMS_over_C_op"]) == Fraction(512, 1)
