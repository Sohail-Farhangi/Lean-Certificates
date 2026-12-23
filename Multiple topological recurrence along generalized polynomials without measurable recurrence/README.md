# Multiple topological recurrence along generalized polynomials without measurable recurrence

**Lean 4 certificate for Theorem A and equation (1.4) of the 23 December 2026 manuscript.** Sohail Farhangi (submitting contributor). The manuscript is marked *100% AI generated*. OpenAI Codex produced this formalization, incorporating earlier Lean code from this repository.

For every $0<\eta<1/2$ and every infinite odometer, the proof constructs **one** infinite set $S$ of positive integers. Every finite family of admissible generalized polynomials gives arbitrarily large returns along $S$, both in minimal topological systems and in finite colorings of the integers. Yet four different systems each have a fixed measurable event of measure greater than $1/2-\eta$ that avoids *every* time in $S$. The weak operator formula holds in the fourth of those systems.

## Where to start

- [Read the precise joint statement](LeanPool-Palomar/Palomar/Challenge.lean#L95). The four clauses are defined just above it.
- [Read the proof](LeanPool-Palomar/Palomar/Solution.lean#L49). The selection of the common periods is in [Witness/Main.lean](LeanPool-Palomar/Witness/Main.lean).
- [Build the modular project and inspect the proof map](LeanPool-Palomar/README.md), or [use the single-file version](Standalone/README.txt).
- [Try two examples](VERIFICATION.md#two-checks-from-a-readers-perspective): simultaneous nonlinear shifts, and four events of measure greater than $49/100$ for the dyadic odometer.
- [Check the verification record](VERIFICATION.md). [SHA256SUMS](SHA256SUMS) covers both editions.

The modular project and the standalone source both depend directly on **mathlib only**. The reused proofs are included, not imported from a separate GitHub project. No manuscript PDF or TeX source is part of this distribution.

| Result | What the formalization requires |
|---|---|
| A(1) | One time beyond each requested bound, common to the full finite list. The base point or the integer translate may depend on the time. |
| A(2a) | A measurable two-point skew product over the supplied odometer, with its product law, ergodicity, and that odometer as its full Kronecker factor. |
| A(2b) | A strictly ergodic, real-analytic, distal torus diffeomorphism with a compact avoiding event. Its Kronecker rotation is by $(\alpha,2\beta)$. |
| A(2c) | A rigid, weakly mixing example. Every complex eigenfunction is constant almost everywhere. |
| A(2d) | A mildly mixing example. Every eligible free ultrafilter generates the full Hilbert space. The reduced maximal spectral type is singular to that of every strongly mixing system. |
| End of A | Both compact extensions have measurable distal rank exactly two. The first three systems are rigid along the same doubles $2S$. |
| (1.4) | On the fourth system, for all complex $L^2$ vectors, the positive powers converge weakly along $S$ to $V(5I/8 + 3(U+U^{-1})/16)$, where $V$ is pullback by the commuting flip. |

The target is the theorem and the displayed limit. This is not a claim that every auxiliary assertion in the manuscript has been formalized, that an independent review has taken place, or that a registry or journal has accepted the work.

[Apache-2.0](LICENSE) · [Source credits and adaptations](LeanPool-Palomar/README.md#source-credits)
