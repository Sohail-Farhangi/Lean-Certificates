# A monothetic Polish group answering Glasner’s question

The main theorem is `Katznelson.Glasner.glasner` in [Glasner/Result.lean](LeanPool-Palomar/Glasner/Result.lean#L60). It has **no hypotheses**. It gives a commutative Polish topological group with a dense cyclic subgroup, no nonconstant continuous homomorphism to `Circle`, and a jointly continuous action on a nonempty compact metrizable space for which the generator moves every point. Both action laws are part of the statement. In particular the action has no global fixed point.

- **[Modular Lean project](LeanPool-Palomar/README.md)** — proof map, sources, build commands, and a [separate statement of the problem](LeanPool-Palomar/Palomar/Challenge.lean#L10).
- **[Standalone version](Standalone/README.txt)** — the same construction in [one Lean file](Standalone/Glasner.lean#L5849), importing only Mathlib.
- **[Verification record](VERIFICATION.md)** — declaration links in both editions, audit results and [SHA-256 checksums](SHA256SUMS).

Both editions reuse the finite-input proofs from [Sohail Farhangi’s Katznelson certificate](https://github.com/Sohail-Farhangi/Lean-Certificates/tree/d3b56049c68d45661d223c3f0fdc34c6f9ebc0cd). All required proofs are included: no separate checkout is necessary. Choose **one** edition; the two define overlapping names. The [modular README](LeanPool-Palomar/README.md#dependency-on-the-katznelson-certificate) identifies the reused files.

The research note itself is not part of this upload. The Lean sources are distributed under [Apache 2.0](LICENSE).
