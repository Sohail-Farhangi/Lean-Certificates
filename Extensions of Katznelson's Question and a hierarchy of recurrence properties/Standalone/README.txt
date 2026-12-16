Extensions of Katznelson's Question and a hierarchy of recurrence properties
Single-file version for Lean 4.36.0-rc1

This folder is its own Lake project. It does not import the adjacent
modular project. Work in a fresh directory, separate from any other
Katznelson project. Install the pinned toolchain using elan. From this
directory:

  lake exe cache get
  lake build Katznelson
  lake env lean -DwarningAsError=true Audit.lean
  lake env lean -DwarningAsError=true Index.lean
  lake env leanchecker -v Katznelson

The first command needs the pinned dependencies and may download a large
Mathlib cache. Do not use lake update to change the lockfile. On Windows,
a short checkout path helps avoid path length problems.

Alternative direct compilation after dependency setup: create the directory
.lake/build/lib/lean if necessary. In place of lake build Katznelson run

  lake env lean -DwarningAsError=true -o .lake/build/lib/lean/Katznelson.olean Katznelson.lean

Then run the audit and leanchecker as above. The long command is one line.
The audit checks the axiom dependencies of the declarations in this file
including private names. The kernel replay checks the module relative to
its imports. Neither is a review of the informal-to-formal translation.

See ../VERIFICATION.md for the statement index and local checks. The proof text in this
version is assembled from the same sources as the modular version, with
local imports replaced by sections. Do not import both versions together.
See LICENSE.
