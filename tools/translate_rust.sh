#!/bin/bash
# Translates to Lean, with Charon and Aeneas, all that the Rust crate runs to verify a signature, with the rest of its
# field, its hash, its points and its encodings, and writes the SHA-256 digests of the sources that were read. The proofs
# of `rust/` speak of this translation and of nothing else.
#
# Usage: translate_rust.sh <folder of the crate> <folder of Aeneas> <build folder> [<output folder>]
#   The output folder is `rust/` by default; `check_proofs.py` gives another one to compare the two.
#   CARGO_RUNNER  a command put before cargo (a memory guard, for example); empty by default.
set -euo pipefail

if [ "$#" -lt 3 ] || [ "$#" -gt 4 ]; then
    echo "usage: $0 <folder of the crate> <folder of Aeneas> <build folder> [<output folder>]" >&2
    exit 2
fi

crate_folder=$(cd "$1" && pwd)
aeneas_folder=$(cd "$2" && pwd)
mkdir -p "$3"
build_folder=$(cd "$3" && pwd)
proofs_folder=$(cd "$(dirname "$0")/.." && pwd)
output_folder=${4:-$proofs_folder/rust}
mkdir -p "$output_folder"
output_folder=$(cd "$output_folder" && pwd)
intermediate_file=$build_folder/field.llbc
read -r -a cargo_runner <<<"${CARGO_RUNNER:-env}"

# The table of the multiples of G that the verification reads.
table_file=tables/verification_generator_tables.bin
# The files that hold the translated functions, their types and this table.
translated_sources=(src/constant_time.rs src/curve.rs src/draft.rs src/encoding.rs src/error.rs src/field.rs
    src/keccak.rs src/limb_layout.rs src/point.rs src/scalar.rs src/tables.rs src/transcript.rs src/verify.rs
    src/verify_multiply.rs src/wnaf.rs "$table_file")

cd "$crate_folder"
CARGO_TARGET_DIR=$build_folder/target PATH=$aeneas_folder:$PATH \
    "${cargo_runner[@]}" "$aeneas_folder/charon" cargo --preset=aeneas \
    --start-from 'crate::field::_' --start-from 'crate::field::FieldElement::_' \
    --start-from 'crate::keccak::_' --start-from 'crate::keccak::Shake256::_' \
    --start-from 'crate::verify::challenge' \
    --start-from 'crate::point::AffinePoint::_' --start-from 'crate::point::JacobianPoint::_' \
    --start-from 'crate::encoding::encode_point' --start-from 'crate::encoding::decode_point' \
    --start-from 'crate::encoding::SignatureParts::_' --start-from 'crate::verify::read_wire' \
    --start-from 'crate::verify::decode_parts' --start-from 'crate::verify::PublicKey::from_bytes' \
    --start-from 'crate::verify::PublicKey::verify' --opaque 'crate::tables::VERIFICATION_FILE' \
    --dest-file "$intermediate_file"

"$aeneas_folder/aeneas" -backend lean -split-files -no-progress-bar -warnings-as-errors \
    -dest "$output_folder" -subdir P521SchnorrRust/Translation "$intermediate_file"

# Aeneas lists the functions it could not translate as axioms, in a template. `FunsExternal.lean` defines
# them, and a new one must stop everything.
translation_folder=$output_folder/P521SchnorrRust/Translation
template=$translation_folder/FunsExternal_Template.lean
untranslated=$(sed -n 's/^axiom \([^ ]*\).*/\1/p' "$template" | sort | paste -sd' ' -)
rm "$template"
expected="core.hint.black_box core.num.I16.unsigned_abs core.num.U64.wrapping_neg tables.VERIFICATION_FILE"
if [ "$untranslated" != "$expected" ]; then
    echo "$0: functions without a translation: $untranslated" >&2
    exit 1
fi

python3 "$proofs_folder/tools/translate_tables.py" "$table_file" "$translation_folder/TableBytes.lean"

shasum -a 256 "${translated_sources[@]}" >"$output_folder/translated-sources.sha256"
echo "translated: ${translated_sources[*]}"
