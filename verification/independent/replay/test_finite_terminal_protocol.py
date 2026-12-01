#!/usr/bin/env python3
"""Regression controls for the actual n15 full-regeneration log protocol."""
import importlib.util
from pathlib import Path
import unittest


HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location(
    "finite_reaudit", HERE / "run_finite_reaudit_ci.py"
)
driver = importlib.util.module_from_spec(spec)
spec.loader.exec_module(driver)

# Exact terminal rows retained by GitHub Actions run 46703683414, job
# 142843846909. The elapsed time is observational and is not proof data.
RUN = """== residue step h6_D0_all ==
allow5=221
t=17 orbit=0 candidate4=42 exact4pack=2 nodes4=847560 nodesL=2 line32=0
t=16 orbit=0 candidate4=45 exact4pack=0 nodes4=805375 nodesL=0 line32=0
t=16 orbit=1 candidate4=50 exact4pack=144 nodes4=11500623 nodesL=144 line32=0
t=15 orbit=0 candidate4=63 exact4pack=0 nodes4=19053795 nodesL=0 line32=0
t=14 orbit=0 candidate4=77 exact4pack=0 nodes4=1039714 nodesL=0 line32=0
t=14 orbit=1 candidate4=59 exact4pack=0 nodes4=129 nodesL=0 line32=0
t=14 orbit=2 candidate4=41 exact4pack=0 nodes4=1 nodesL=0 line32=0
t=14 orbit=3 candidate4=33 exact4pack=0 nodes4=1 nodesL=0 line32=0
t=14 orbit=4 candidate4=51 exact4pack=0 nodes4=9 nodesL=0 line32=0
t=14 orbit=5 candidate4=25 exact4pack=0 nodes4=1 nodesL=0 line32=0
t=14 orbit=6 candidate4=65 exact4pack=0 nodes4=23147675 nodesL=0 line32=0
t=14 orbit=7 candidate4=33 exact4pack=0 nodes4=1 nodesL=0 line32=0
t=14 orbit=8 candidate4=53 exact4pack=0 nodes4=1 nodesL=0 line32=0
total_nodes4=56394885 total_nodesL=146 elapsed=25.784
Erdos 506 h6 D0 all 13 five-family orbit terminals: PASSED
"""
FIRST = next(line for line in RUN.splitlines(True) if line.startswith("t="))
N8 = (HERE / "test-data/n8-leave.log").read_text(encoding="utf-8")
B51 = (HERE / "test-data/n11-b51.log").read_text(encoding="utf-8")
B51_TERMINAL = """DISJOINT=(3,5,11,21,25,30,38,40,44,48,50)
COLLINEAR=(3,12,21,21,26,26,38,38,41,41,48)
TRIANGLE=(3,12,21,22,25,26,37,38,41,42,48)
SURVIVORS={DISJOINT,COLLINEAR,TRIANGLE}
"""


class FiniteTerminalProtocol(unittest.TestCase):
    def reject(self, text):
        with self.assertRaises(RuntimeError):
            driver.validate_n15_terminal_passes(text)

    def test_both_actual_complete_runs(self):
        result = driver.validate_n15_terminal_passes(RUN + RUN)
        self.assertEqual(result["complete_runs"], 2)
        self.assertEqual(result["unique_terminal_ids"], 13)
        self.assertEqual(result["executed_terminal_jobs"], 26)

    def test_a_missing_run_is_rejected(self):
        self.reject(RUN)

    def test_an_extra_run_is_rejected(self):
        self.reject(RUN * 3)

    def test_incomplete_second_run_cannot_hide_behind_first(self):
        self.reject(RUN + RUN.replace(FIRST, "", 1))

    def test_duplicate_id_cannot_replace_missing_id(self):
        self.reject(RUN + RUN.replace("t=17 orbit=0", "t=16 orbit=0", 1))

    def test_positive_survivor_is_rejected(self):
        self.reject(RUN + RUN.replace("line32=0", "line32=1", 1))

    def test_malformed_row_is_rejected(self):
        self.reject(RUN + RUN.replace("line32=0", "line32=UNKNOWN", 1))

    def test_unfinished_run_is_rejected(self):
        self.reject(RUN + RUN.rsplit("Erdos 506", 1)[0])

    def test_stray_row_is_rejected(self):
        self.reject(FIRST + RUN + RUN)

    def test_incorrect_node_totals_are_rejected(self):
        self.reject(RUN + RUN.replace("total_nodesL=146", "total_nodesL=145"))

    def test_missing_domain_count_is_rejected(self):
        self.reject(RUN + RUN.replace("allow5=221\n", ""))

    def test_disagreement_between_complete_runs_is_rejected(self):
        self.reject(RUN + RUN.replace("candidate4=42", "candidate4=43", 1))


class LowerBoundCoverage(unittest.TestCase):
    def test_actual_n8_leave_census(self):
        self.assertEqual(driver.validate_n8_leave(N8)["labelled_leaves"], 1855)

    def test_n8_missing_type_is_rejected(self):
        row = next(line for line in N8.splitlines(True) if line.startswith("type count"))
        with self.assertRaises(RuntimeError):
            driver.validate_n8_leave(N8.replace(row, ""))

    def test_n8_false_boundary_is_rejected(self):
        with self.assertRaises(RuntimeError):
            driver.validate_n8_leave(N8.replace("boundary(1236)", "boundary(1237)"))

    def test_actual_b51_census_and_terminal_link(self):
        self.assertEqual(driver.validate_n11_b51_census(B51, B51_TERMINAL)["systems"], 32)

    def test_b51_missing_unsat_case_is_rejected(self):
        row = next(line for line in B51.splitlines(True) if line.startswith("system 0 "))
        with self.assertRaises(RuntimeError):
            driver.validate_n11_b51_census(B51.replace(row, ""), B51_TERMINAL)

    def test_b51_duplicate_id_is_rejected(self):
        with self.assertRaises(RuntimeError):
            driver.validate_n11_b51_census(B51.replace("system 31 ", "system 30 "), B51_TERMINAL)

    def test_b51_wrong_terminal_input_is_rejected(self):
        with self.assertRaises(RuntimeError):
            driver.validate_n11_b51_census(B51, B51_TERMINAL.replace("48,50)", "48,49)"))

    def test_b51_unknown_status_is_rejected(self):
        with self.assertRaises(RuntimeError):
            driver.validate_n11_b51_census(B51.replace("completion=SAT", "completion=UNKNOWN", 1), B51_TERMINAL)

    def test_b51_wrong_total_is_rejected(self):
        with self.assertRaises(RuntimeError):
            driver.validate_n11_b51_census(B51.replace("completion_search_nodes=264501", "completion_search_nodes=264500"), B51_TERMINAL)


if __name__ == "__main__":
    unittest.main()
