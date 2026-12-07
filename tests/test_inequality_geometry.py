"""Pytest suite for Exact Discrete-to-Integral Inequality Geometry."""

import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

import verify_zero_float as vzf  # noqa: E402


def test_zero_float_ast_audit() -> None:
    res = vzf.assert_zero_float_ast(ROOT / "scripts" / "verify_zero_float.py")
    assert res["status"] == "ZERO_FLOAT_AST_CLEAN"
    assert res["float_literals"] == 0
    assert res["float_calls"] == 0
    assert res["evalf_calls"] == 0


def test_section2_carleman_pade() -> None:
    res = vzf.verify_section2_carleman_pade()
    assert res["prod_n8"] == str(9**8)
    assert res["c_u3"] == "-5/288"
    assert res["c_u4"] == "67/2160"
    assert res["c_l4"] == "17/2160"
    assert res["c_l5"] == "-3089/207360"
    assert res["shifted_const_term"] == "252105839"


def test_section3_hardy_gram() -> None:
    res = vzf.verify_section3_hardy_gram()
    assert res["det_N6"] == "1/518400"
    assert res["inv_trace_N6"] == "146"
    assert res["wallis_rq_N6"] == "10881/6548"


def test_section4_copson_dual() -> None:
    res = vzf.verify_section4_copson_dual()
    assert res["dual_wallis_rq_N5"] == "208669/436961"


def test_section5_hilbert_matrix() -> None:
    res = vzf.verify_section5_hilbert_matrix()
    assert res["inv_sum_N6"] == "36"
    assert res["max_diag_N6"] == "4410000"


def test_section6_opial_identities() -> None:
    res = vzf.verify_section6_opial_identities()
    assert res["C_mid_N3"] == "2/3"
    assert res["C_mid_N5"] == "6/5"
    assert res["C_mid_N6"] == "3/2"
    assert res["C_mid_N9"] == "20/9"
