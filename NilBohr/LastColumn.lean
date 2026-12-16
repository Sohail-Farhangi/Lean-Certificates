module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Tactic

/-!
# The scalar induction in last-column decoding (Lemma 3.8)

The terminal virtual integer correction is -1, so that the last recurrence
`e = z - x * (-1)` is exactly `e = x + z`.  This formulation isolates the
downward induction from the separate matrix-entry multiplication identity.
-/

@[expose] public section

noncomputable section

namespace NilBohr.LastColumn

/-- Nested nearest-integer multiplication, with a virtual terminal value 1. -/
def nested : List ℝ → ℝ
  | [] => 1
  | x :: xs => x * (round (nested xs) : ℝ)

@[simp] theorem nested_nil : nested [] = 1 := rfl

@[simp] theorem nested_singleton (x : ℝ) : nested [x] = x := by
  simp [nested]

/-- A centered residual identifies the integer correction uniquely. -/
theorem correction_unique (x e : ℝ) (z : ℤ)
    (he : e = x + (z : ℝ))
    (hlower : -(1 / 2 : ℝ) ≤ e) (hupper : e < 1 / 2) :
    z = -round x := by
  have hr : round x = -z := by
    apply round_eq_iff.mpr
    constructor <;> push_cast <;> linarith
  omega

/-- The recursively specified integer correction and centered last-column errors. -/
def Decodes : List ℝ → List ℤ → List ℝ → Prop
  | [], [], [] => True
  | x :: xs, z :: zs, e :: es =>
      Decodes xs zs es ∧
      e = (z : ℝ) - x * ((zs.headD (-1) : ℤ) : ℝ) ∧
      -(1 / 2 : ℝ) ≤ e ∧ e < 1 / 2
  | _, _, _ => False

/-- The scalar downward induction underlying the integer part of Lemma 3.8. -/
theorem decoding_integer (xs : List ℝ) (zs : List ℤ) (es : List ℝ)
    (h : Decodes xs zs es) : zs.headD (-1) = -round (nested xs) := by
  induction xs generalizing zs es with
  | nil =>
      cases zs <;> cases es <;> simp_all [Decodes, nested]
  | cons x xs ih =>
      cases zs with
      | nil => simp [Decodes] at h
      | cons z zs =>
          cases es with
          | nil => simp [Decodes] at h
          | cons e es =>
              rcases h with ⟨htail, he, hlo, hhi⟩
              have htailInt := ih zs es htail
              have he' : e = nested (x :: xs) + (z : ℝ) := by
                rw [he, htailInt]
                simp only [nested, Int.cast_neg]
                ring
              simpa using correction_unique (nested (x :: xs)) e z he' hlo hhi

/-- Last-column decoding, in recurrence form: the residual is the centered
fractional part of the nested expression. -/
theorem decoding_residual (x : ℝ) (xs : List ℝ) (z : ℤ) (zs : List ℤ)
    (e : ℝ) (es : List ℝ) (h : Decodes (x :: xs) (z :: zs) (e :: es)) :
    nested (x :: xs) + (z : ℝ) = e ∧
      |nested (x :: xs) - (round (nested (x :: xs)) : ℝ)| = |e| := by
  rcases h with ⟨htail, he, hlo, hhi⟩
  have htailInt := decoding_integer xs zs es htail
  have he' : e = nested (x :: xs) + (z : ℝ) := by
    rw [he, htailInt]
    simp only [nested, Int.cast_neg]
    ring
  have hz := correction_unique (nested (x :: xs)) e z he' hlo hhi
  constructor
  · exact he'.symm
  · rw [he', hz]
    simp [sub_eq_add_neg]

end NilBohr.LastColumn
