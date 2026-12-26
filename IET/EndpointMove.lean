module
public import IET.Endpoint
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

/-! # The two elementary right moves in endpoint coordinates

Each generator is the affine relation top = q * bottom + u. The loser
undergoes the chronological word b,a, hence u' = u b + q b * u a.
-/

@[expose] public section

namespace IET.Endpoint
noncomputable section

variable {ι F : Type*} [DecidableEq ι] [Field F]
  {q : ι → Fˣ} {d : Data ι F} {a b : ι}

def topMove (q : ι → Fˣ) (d : Data ι F) (a b : ι) : Data ι F :=
  let z := d.r a + (d.l b - d.r b) / (q a : F)
  ⟨d.L, Function.update d.R a (d.l b), Function.update d.l b z,
    Function.update (Function.update d.r a z) b (d.r a)⟩

def bottomMove (q : ι → Fˣ) (d : Data ι F) (a b : ι) : Data ι F :=
  let z := d.R b + (q b : F) * (d.L a - d.R a)
  ⟨Function.update d.L a z, Function.update (Function.update d.R b z) a (d.R b),
    d.l, Function.update d.r b (d.L a)⟩

def gain (q : ι → Fˣ) (a b i : ι) : ι → Fˣ := Function.update q i (q b * q a)

def prefixAct (q : ι → Fˣ) (a b i : ι) (u : ι → F) : ι → F :=
  Function.update u i (u b + (q b : F) * u a)

omit [DecidableEq ι] in
theorem right_cochain (hd : Fits q d) (i : ι) :
    cochain q d i = d.R i - (q i : F) * d.r i := by
  unfold cochain
  linear_combination -(hd i)

theorem top_fits (hab : a ≠ b) (he : d.R a = d.r b) (hd : Fits q d) :
    Fits (gain q a b b) (topMove q d a b) := by
  intro i
  have ha : (q a : F) ≠ 0 := (q a).ne_zero
  by_cases h : i = a
  · subst i
    simp only [topMove, gain, Function.update_self, Function.update_of_ne hab]
    field_simp
    linear_combination hd a - he
  by_cases h' : i = b
  · subst i
    simp only [topMove, gain, Function.update_self, Function.update_of_ne hab.symm, Units.val_mul]
    field_simp
    linear_combination hd b
  simpa [topMove, gain, h, h'] using hd i

theorem bottom_fits (hab : a ≠ b) (he : d.R a = d.r b) (hd : Fits q d) :
    Fits (gain q a b a) (bottomMove q d a b) := by
  intro i
  by_cases h : i = a
  · subst i
    simp only [bottomMove, gain, Function.update_self, Function.update_of_ne hab, Units.val_mul]
    linear_combination (q b : F) * hd a
  by_cases h' : i = b
  · subst i
    simp only [bottomMove, gain, Function.update_self, Function.update_of_ne hab.symm]
    linear_combination hd b - (q b : F) * he
  simpa [bottomMove, gain, h, h'] using hd i

theorem top_cochain (he : d.R a = d.r b) (hd : Fits q d) :
    cochain (gain q a b b) (topMove q d a b) = prefixAct q a b b (cochain q d) := by
  funext i
  by_cases h : i = b
  · subst i
    rw [prefixAct, Function.update_self, right_cochain hd a, he]
    simp only [topMove, gain, cochain, Function.update_self, Units.val_mul]
    have ha := (q a).ne_zero
    field_simp
    ring
  simp [cochain, gain, topMove, prefixAct, h]

theorem bottom_cochain (he : d.R a = d.r b) (hd : Fits q d) :
    cochain (gain q a b a) (bottomMove q d a b) = prefixAct q a b a (cochain q d) := by
  funext i
  by_cases h : i = a
  · subst i
    rw [prefixAct, Function.update_self, right_cochain hd b]
    simp only [bottomMove, gain, cochain, Function.update_self, Units.val_mul, he]
    ring
  simp [cochain, gain, bottomMove, prefixAct, h]

end
end IET.Endpoint
