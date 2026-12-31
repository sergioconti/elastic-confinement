#!/bin/bash
# Checks the nine theorems with two proof checkers, starting from the files compiled by `lake build`:
# Lean's own kernel (leanchecker) and nanoda, an independent checker written in Rust. Both are part of
# the Lean distribution. They get the nine theorems with everything they depend on, including the parts
# of Mathlib, in one file of about 1 GB. Usage, in the main folder:  lake build && bash scripts/check.sh
set -e -o pipefail
cd "$(dirname "$0")/.."
bin="$(lean --print-prefix)/bin"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
thms="confinementLowerBound physicalConfinement freeConfinement freeConfinement3d physicalConfinement3d
  confinementLowerBound3d vonKarmanSolution periodicIsometry vonKarmanCompression"

echo "exporting"
lake env "$bin/leanexport" Confinement.MainThreeD -- $(printf 'Confinement.%s ' $thms) > "$tmp/export.ndjson"

echo "checking, a few minutes"
: > "$tmp/statements.txt"
cat > "$tmp/config.json" <<EOF
{"export_file_path": "$tmp/export.ndjson", "use_stdin": false,
 "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"], "unpermitted_axiom_hard_error": true,
 "nat_extension": true, "string_extension": true,
 "pp_declars": [$(printf '"Confinement.%s",' $thms | sed 's/,$//')],
 "pp_output_path": "$tmp/statements.txt", "pp_to_stdout": false, "print_success_message": true}
EOF
"$bin/leanchecker" --from-export "$tmp/export.ndjson" & lean=$!
"$bin/nanoda_bin" "$tmp/config.json" & nanoda=$!
ok=1
wait $lean || { echo "leanchecker: FAILED"; ok=0; }
wait $nanoda || { echo "nanoda: FAILED"; ok=0; }
[ $ok = 1 ] || exit 1

# the export does not fail if a theorem is missing, so we check that all nine are there
for t in $thms; do
  grep "^theorem Confinement.$t :" "$tmp/statements.txt" || { echo "missing: $t"; exit 1; }
done
echo "all checks passed"
