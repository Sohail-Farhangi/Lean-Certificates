# A monothetic Polish group answering Glasner’s question

The main theorem is `Katznelson.Glasner.glasner` in [Glasner/Result.lean](LeanPool-Palomar/Glasner/Result.lean#L60). It has **no hypotheses**. It gives a commutative Polish topological group with a dense cyclic subgroup, no nonconstant continuous homomorphism to `Circle`, and a jointly continuous action on a nonempty compact metrizable space for which the generator moves every point. Both action laws are part of the statement. In particular the action has no global fixed point.

- **[Modular Lean project](LeanPool-Palomar/README.md)** — proof map, sources, build commands, and a [separate statement of the problem](LeanPool-Palomar/Palomar/Challenge.lean#L11).
- **[Standalone version](Standalone/README.txt)** — the same construction in [one Lean file](Standalone/Glasner.lean#L19613), importing only Mathlib.
- **[Verification record](VERIFICATION.md)** — declaration links in both editions, audit results and [SHA-256 checksums](SHA256SUMS).

The sole article input is [the new nil-Bohr certificate](https://github.com/Sohail-Farhangi/Extensions-of-Katznelsons-Question-and-a-hierarchy-of-recurrence-properties/tree/f1505581dfffdf5140bb9b40c9d9a3554d103c19). All 183 required files are included, byte for byte. See the [dependency explanation](LeanPool-Palomar/README.md#dependency-on-the-revised-article) and [per-file digests](LeanPool-Palomar/DEPENDENCIES.sha256). Choose one edition; they define overlapping names.

The research note itself is not part of this upload. The Lean sources are distributed under [Apache 2.0](LICENSE).
