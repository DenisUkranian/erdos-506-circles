#!/usr/bin/env bash
# v1.0.3: the old n=14 mathematical certificate has been withdrawn.
echo 'NONCERTIFYING_N14_LEGACY: the sigma-one certificate and root-order coverage are invalid or incomplete.' >&2
echo 'Use the outer verify.py --full --lean-source PATH for the independent formal replacement.' >&2
exit 64
# Historical implementation is retained below for source comparison only.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"
echo '=== Erdős #506 n=14 FAST FINAL AUDIT ==='

python3 proof/verify_caps_and_construction.py

# Internal small orchard checks used by deletion layers / sigma=1.
g++ -O3 -std=c++17 inherited_v36/new_move/verify_erdos506_real_orchard_12_11_10_root.cpp -o /tmp/e506_orch_small
for spec in '11 5 5 15' '10 5 4 12' '9 4 5 9'; do
  read -r -a a <<< "$spec"
  out=$(/tmp/e506_orch_small "${a[@]}" 60)
  test "$out" = 'NO'
done
python3 sigma1/verify_sigma1_coverage_and_logs.py

python3 lower_B/verify_local_674_over35.py
python3 lower_B/verify_B9596_farkas.py
python3 lower_B/verify_B96_support_reduction.py
python3 lower_B/verify_erdos506_n14_B96_281240_farkas.py
g++ -O3 -std=c++17 lower_B/verify_erdos506_n14_B96_281240_residuals.cpp -o /tmp/e506_b96_28
/tmp/e506_b96_28
python3 lower_B/verify_erdos506_n14_B96_311140_reduction.py
g++ -O3 -std=c++17 lower_B/verify_erdos506_n14_B96_311140_residuals.cpp -o /tmp/e506_b96_31
for i in 0 1 2; do /tmp/e506_b96_31 "$i"; done
python3 lower_B/verify_B96_late_logs.py

echo '=== B=97 ==='
bash inherited_v36/run_B97_only.sh

echo '=== High-B line skeletons ==='
python3 top_level/verify_highB_line_skeletons.py
python3 inherited_v36/new_move/verify_erdos506_n14_B98_625010_parity.py

g++ -O3 -std=c++17 inherited_v36/new_move/verify_erdos506_real_orchard13_le23_root.cpp -o /tmp/e506_orch13
for spec in '3 19' '6 18'; do read -r -a a <<< "$spec"; out=$(/tmp/e506_orch13 "${a[@]}" 60); test "$out" = 'NO'; done

g++ -O3 -std=c++17 inherited_v36/new_move/verify_erdos506_n14_B9899_72610_rootC.cpp -o /tmp/e506_72610
out=$(/tmp/e506_72610 7 26 1 1 6 0 60); test "$out" = 'NO'

python3 inherited_v36/new_move/verify_erdos506_n14_102700_PD_orbit_coverage.py
g++ -O3 -std=c++17 inherited_v36/new_move/verify_erdos506_n14_102700_PD_four_orbits.cpp -o /tmp/e506_pd4
for o in 0 1 2 3; do out=$(/tmp/e506_pd4 30 "$o"); test "$out" = 'NO'; done

# Build portable copies used by the new top-level wrappers.
g++ -O3 -std=c++17 top_level/root_generic13.cpp -o top_level/root_generic13
g++ -O3 -std=c++17 top_level/root_quota13.cpp -o top_level/root_quota13
g++ -O3 -std=c++17 top_level/root_quota13_4.cpp -o top_level/root_quota13_4
python3 top_level/verify_10251_complete.py
python3 top_level/verify_7242_complete.py

# Internal replacement for the old orchard-27 branch at L=28.
out=$(top_level/root_generic13 7 28 0 1 6 0 60); test "$out" = 'NO'
echo 'L=28 vector (7,28,0,0,0): internal pseudoline terminal PASSED'
echo 'L=28 vector (4,27,1,0,0): uses external Cuntz simplicial classification'

echo '=== Final (13,26,0) circle layer ==='
python3 final_13260/verify_120_to_34_farkas.py
python3 final_13260/verify_13260_34_coverage.py
python3 final_13260/verify_13260_farkas19.py
python3 final_13260/verify_13260_anchor_duals.py
for f in verify_13260_profile_3224115_Cpair verify_13260_profile_3421125_integrality verify_13260_mixed_Dpair verify_13260_Droot_no_second7 verify_13260_Cfamily_z8 verify_13260_Cfamily_final verify_13260_Croot_residual56_terminal; do
  g++ -O3 -std=c++17 "final_13260/${f}.cpp" -o "/tmp/$f"
  "/tmp/$f"
done

python3 proof/verify_caps_and_construction.py >/dev/null

echo '=== FAST FINAL N14 AUDIT: PASSED ==='
echo 'Working computer-assisted conclusion: f(14)=73 (externally unrefereed).'
