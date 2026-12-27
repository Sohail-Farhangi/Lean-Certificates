Extensions of Katznelson's Question and a hierarchy of recurrence properties
95-page version of 23 December 2026 | Lean 4.36.0-rc1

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

The file has 161,690 lines. Search for "def ArticleA" through "def ArticleD"
in the namespace Katznelson.Submission or start from ../VERIFICATION.md.
There are 361 indexed names, including the Kříž example in Section 1.1
and the finite-configuration correspondence in Section 29.
The separate Audit.lean checks transitive axiom dependencies, including
private declarations. Reach.lean tests proof dependencies of A-D.

See ../README.md, ../VERIFICATION.md and LICENSE. A successful replay
does not certify an informal-to-formal translation or external review.
