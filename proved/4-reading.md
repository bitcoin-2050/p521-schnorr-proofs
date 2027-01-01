# 4. Reading a key and a signature

A key and a signature arrive as bytes, from anyone. The library must accept the right ones and refuse all the others, always for the same reason. If two byte strings meant the same signature, anyone could change the bytes of a transaction without its owner. If one node read what another refused, they would no longer follow the same chain.

```text
public key   66 bytes    x, and the parity of y in the highest bit
signature   131 bytes    the point R, written like a key, then the number s;
                         the highest bit of s is kept in the first byte of R
```

## Theorems

[Encoding.lean](../specification/P521Schnorr/Encoding.lean) says what a reader answers to any bytes: the point or the signature that they encode, or the first reason to refuse them. Two theorems say that this answer is unique. So a theorem that gives the answer of the code says everything: what it accepts, what it refuses, and why.

| What is proved | In Lean |
| --- | --- |
| Any bytes have one reading as a point, and only one | `PointReading`<br>[pointReading_isUnique](../rust/P521SchnorrRust/EncodingsReadings.lean#L164) |
| Any bytes have one reading as a signature, and only one | `SignatureReading`<br>[signatureReading_isUnique](../rust/P521SchnorrRust/EncodingsReadings.lean#L312) |

Each link leads to the line where the theorem is stated.

| What it computes | Rust | C |
| --- | --- | --- |
| **A point** | | |
| The 66 bytes of a point | `encode_point`<br>[encodePoint_spec](../rust/P521SchnorrRust/EncodingsPoint.lean#L57) | `p521_encode_point`<br>[body_encode_point](../c/proofs/Encoding.v#L37) |
| x and the parity of y, or the reason to refuse the bytes | `decode_coordinate`<br>[decodeCoordinate_spec](../rust/P521SchnorrRust/EncodingsPoint.lean#L110) | `p521_decode_coordinate`<br>[body_decode_coordinate](../c/proofs/Encoding.v#L59) |
| The point, or the reason to refuse the bytes | `decode_point`<br>[decodePoint_spec](../rust/P521SchnorrRust/EncodingsPoint.lean#L170) | `p521_decode_point`<br>[body_decode_point](../c/proofs/Encoding.v#L100) |
| **A public key** | | |
| The key, or the reason to refuse bytes of any length | `PublicKey::from_bytes`<br>[publicKeyFromBytes_spec](../rust/P521SchnorrRust/EncodingsPoint.lean#L226) | `p521_schnorr_public_key_parse`<br>[body_public_key_parse](../c/proofs/PublicKey.v#L172) |
| The 66 bytes of a key | | `p521_schnorr_public_key_serialize`<br>[body_public_key_serialize](../c/proofs/PublicKey.v#L120) |
| A key written from its point | | `p521_public_key_set`<br>[body_public_key_set](../c/proofs/PublicKey.v#L96) |
| The point of a key, and whether it is on the curve | | `p521_public_key_point`<br>[body_public_key_point](../c/proofs/Verify.v#L101) |
| A refusal: its status, and the key set to zero | | `p521_public_key_status`<br>[body_public_key_status](../c/proofs/PublicKey.v#L43)<br>`p521_public_key_zero`<br>[body_public_key_zero](../c/proofs/PublicKey.v#L83) |
| **A signature** | | |
| Its two parts, or the reason to refuse bytes of any length | `read_wire`<br>[readWire_spec](../rust/P521SchnorrRust/EncodingsVerifier.lean#L38) | `p521_read_wire`<br>[body_read_wire](../c/proofs/Verify.v#L162) |
| R and s from the two parts, or the reason to refuse them | `decode_parts`<br>[decodeParts_spec](../rust/P521SchnorrRust/EncodingsVerifier.lean#L99) | `p521_decode_parts`<br>[body_decode_parts](../c/proofs/Verify.v#L37) |
| Both steps together | `readSignature`<br>[readSignature_spec](../rust/P521SchnorrRust/EncodingsVerifier.lean#L152) | `p521_decode_signature`<br>[body_decode_signature](../c/proofs/Verify.v#L389) |
| 131 bytes cut into the bytes of R and of s | `SignatureParts::split`<br>[split_spec](../rust/P521SchnorrRust/EncodingsSignature.lean#L153) | `p521_split_signature`<br>[body_split_signature](../c/proofs/Encoding.v#L147) |
| The signature made of both | `SignatureParts::join`<br>[join_spec](../rust/P521SchnorrRust/EncodingsSignature.lean#L247) | `p521_join_signature`<br>[body_join_signature](../c/proofs/Encoding.v#L220) |
| **Small steps** | | |
| Where the detail of an error goes | | `p521_start_detail`<br>[body_start_detail](../c/proofs/PublicKey.v#L28) |
| Bytes copied, bytes set to zero | | `p521_copy_bytes`<br>[body_copy_bytes](../c/proofs/Encoding.v#L16)<br>`p521_zero_bytes`<br>[body_zero_bytes](../c/proofs/PublicKey.v#L15) |

## Exactly what they say

- **Any bytes.** The theorems hold for bytes of any length where the function takes a length. The bytes are accepted exactly when they encode a point or a signature. Otherwise the answer is the first cause of refusal, in the order of `Encoding.lean`.
- **A signature** is refused when it does not have 131 bytes, when a reserved bit is set, when R is not a point, or when s is n or more.
- **Cutting a signature** does not look at the reserved bits. So `decode_parts` asks for an R without a reserved bit, and `split` leaves none.
- **Joining a signature** has a condition. In Rust the first byte of s must be below 128: it is always 0 or 1. In C it must be 0 or 1, and no reserved bit may be set in R.
- **`readSignature`** is not in the crate: it is `read_wire`, then `decode_parts`, as `PublicKey::verify` calls them.
- **In C**, a refused key is set to zero. The functions read and write only the memory they were given, and do nothing undefined. They include every function of `src/encoding.h`.

---

[← Points of the curve](3-points.md) · [All the blocks](../README.md#what-is-proved) · [SHAKE256 and the challenge →](5-shake256.md)
