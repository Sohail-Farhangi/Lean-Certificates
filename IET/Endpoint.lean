module
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.List.Basic
public import Mathlib.Tactic.Ring

/-! # Endpoint potentials for the two exchange orders -/

@[expose] public section

namespace IET.Endpoint

structure Data (ι F : Type*) where
  L : ι → F
  R : ι → F
  l : ι → F
  r : ι → F

variable {ι F : Type*}

def Path (a b : ι → F) : F → List ι → F → Prop
  | x, [], y => x = y
  | x, i :: w, y => a i = x ∧ Path a b (b i) w y

variable [Field F]

def Fits (q : ι → Fˣ) (d : Data ι F) : Prop :=
  ∀ i, d.R i - d.L i = (q i : F) * (d.r i - d.l i)

def cochain (q : ι → Fˣ) (d : Data ι F) (i : ι) : F := d.L i - (q i : F) * d.l i

def cycle (d : Data ι F) (i : ι) : F := d.R i - d.L i

end IET.Endpoint
