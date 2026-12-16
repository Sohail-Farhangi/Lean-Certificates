A monothetic Polish group answering Glasner's question
======================================================

Open Glasner.lean and search for "theorem glasner :" (line 5849).
The theorem constructs a monothetic Polish group with no nontrivial
continuous circle characters and a jointly continuous action on a
nonempty compact metrizable space whose generator fixes no point.

Dependency on the Katznelson certificate
----------------------------------------
The only imports in this file are Mathlib modules. The proof nevertheless
uses existing Lean work: it includes the required finite rotation, sphere
map and related proofs from Sohail Farhangi's Katznelson certificate,
with unused material omitted and module boundaries adapted:
https://github.com/Sohail-Farhangi/Lean-Certificates/tree/d3b56049c68d45661d223c3f0fdc34c6f9ebc0cd

The new argument starts at the heading "Glasner.Aut". No second project,
additional assumptions or downloaded Katznelson files are needed. Do not
also import the modular edition or the original Katznelson project. Some
names are shared. See ../LeanPool-Palomar/README.md for references and
a guide to the proof. The sources are licensed under Apache 2.0.

Reproduction
------------
Use elan with the supplied toolchain (Lean 4.36.0-rc1) and lockfile.
Mathlib revision: 3d14fd9a313ac35ed4b5c653ed5d99157c9e29f6
From this directory, run:

    lake exe cache get
    lake build Glasner
    lake env lean -DwarningAsError=true Audit.lean
    lake env leanchecker Glasner

Audit.lean checks transitive axiom dependencies and includes private names.
The local run checked 1,388 declarations, including 134 private names.
The main theorem uses only propext, Classical.choice and Quot.sound.
The last command replays the proof module against its Mathlib imports.
These checks address the formal theorem, not external mathematical review.
