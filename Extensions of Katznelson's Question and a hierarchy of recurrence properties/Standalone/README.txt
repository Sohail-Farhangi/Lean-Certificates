Extensions of Katznelson's Question and a hierarchy of recurrence properties
100-page version of 29 December 2026 | Lean 4.36.0-rc1

This is an independent Lake project. Use elan and the included lockfile.
From this directory run:

  lake exe cache get
  lake build Katznelson
  lake env lean -DwarningAsError=true Index.lean
  lake env lean -DwarningAsError=true Audit.lean
  lake env lean -DwarningAsError=true Reach.lean
  lake env leanchecker -v Katznelson

Optional replay of dependencies as well as the project:

  lake env leanchecker --fresh -v Katznelson

Use a short checkout path on Windows. The first step may download a large
Mathlib cache. The single proof file is also memory-intensive to compile.
To reduce parallelism one may set LEAN_NUM_THREADS before invoking Lake.
Do not use lake update or import the modular version into this project.

This edition has 174,710 lines. Search for "def ArticleA" through
"def ArticleD" in Katznelson.Submission or start at ../VERIFICATION.md.
Theorem B and Theorem C use four consecutive inverse translates of
the missed open set. The binary witness in D uses eleven. The optimal
uniform bound in Question 29.2 is not asserted. See also ShortCover.optimalB,
ShortCover.optimalC, Eleven.Tempo.words and Eleven.range_cover.

Index.lean checks 510 names, derives the expanded headline statements
and reports the axioms of 205 selected targets. Audit.lean checks all
project declarations, including private declarations. Reach.lean checks
the proof dependencies of the statements for A-D and 45 alignments
for the 44 numbered results (two clauses of Lemma 16.2).

See ../README.md, ../VERIFICATION.md and LICENSE. The kernel checks
formal statements, not their correspondence to the prose.
