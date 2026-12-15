#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/lean"
lake exe cache get
lake build
cat > /tmp/magnif_axioms.lean <<'LEAN'
import Magnif
#print axioms Magnif.vertexParity_ne_zero
#print axioms Magnif.card_collision_le
#print axioms Magnif.card_comp_zero_le
#print axioms Magnif.card_finalLayer_zero_le
#print axioms Magnif.layer_exponent
#print axioms Magnif.gate_sum_le
#print axioms Magnif.barrier_gap
LEAN
lake env lean /tmp/magnif_axioms.lean
! grep -rnw "sorry" Magnif Magnif.lean
cd ../scripts
python3 luw_char2.py 2 2 --slice
python3 luw_char2.py 3 2
python3 luw_char2.py 2 3
python3 exponents.py
