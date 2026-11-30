#!/usr/bin/env bash
# v1.0.3: the old n=14 mathematical certificate has been withdrawn.
echo 'NONCERTIFYING_N14_LEGACY: the sigma-one certificate and root-order coverage are invalid or incomplete.' >&2
echo 'Use the outer verify.py --full --lean-source PATH for the independent formal replacement.' >&2
exit 64
# Historical implementation is retained below for source comparison only.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"
bash run_fast_final_n14.sh

echo '=== EXTENDED: regenerate all 86 sigma=1 root searches ==='
g++ -O3 -std=c++17 sigma1/root_local12.cpp -o /tmp/e506_sigma1_root
rm -rf /tmp/e506_sigma1_rerun; mkdir -p /tmp/e506_sigma1_rerun
export ROOT
cat sigma1/sigma1_jobs.txt | nl -v0 -w3 -s'|' | xargs -P4 -I{} bash -lc '
 line="{}"; idx=${line%%|*}; rest=${line#*|}; ti=${rest%%|*}; rest=${rest#*|}; t=${rest%%|*}; a=${rest#*|};
 out=$(/tmp/e506_sigma1_root $t $a 180 2> /tmp/e506_sigma1_rerun/${idx}.err); test "$out" = NO; grep -q "timed=0" /tmp/e506_sigma1_rerun/${idx}.err
'
test "$(find /tmp/e506_sigma1_rerun -name '*.err' | wc -l)" -eq 86
echo 'sigma=1 86-job full regeneration: PASSED'

echo '=== EXTENDED: regenerate slow B=96 support-9 classifications ==='
g++ -O3 -std=c++17 lower_B/b96_support9_scan_fast.cpp -o /tmp/e506_b96_s9scan
/tmp/e506_b96_s9scan 34 10 48 | tee /tmp/e506_b96_34_s9scan.txt
/tmp/e506_b96_s9scan 37 9 46 | tee /tmp/e506_b96_37_s9scan.txt
# The terminal scenarios extracted from these classifications are rerun independently.
g++ -O3 -std=c++17 lower_B/b96_support9_allzero.cpp -o /tmp/e506_b96_zero
for i in 0 1 2 3 4 5 6; do /tmp/e506_b96_zero "$i" | grep -q 'result=NO'; done

echo '=== EXTENDED: all 286 labelled placements for (10,27,0) ==='
g++ -O3 -std=c++17 inherited_v36/new_move/verify_erdos506_n14_102700_PD_all_labelled.cpp -o /tmp/e506_102700_all
# The source accepts a labelled placement index; the Python cross-check batches all 286.
python3 inherited_v36/new_move/crosscheck_erdos506_n14_102700_all_286.py /tmp/e506_102700_all 60

echo '=== EXTENDED FINAL N14 AUDIT: PASSED ==='
