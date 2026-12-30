module

public import Sharp.BooleanDual

/-! # The coordinate parametrization omits no characters -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace Sharp

/-- An unrestricted complex character: for this discrete group every one is continuous,
and the order-two law forces its image to be in the unit circle. -/
def IsBoolChar (u : BoolGroup → ℂ) : Prop :=
  u 0 = 1 ∧ ∀ g h, u (g + h) = u g * u h

theorem chi_character (ω : BoolDual) : IsBoolChar (fun g => (chi g ω : ℂ)) :=
  ⟨boolean_phases.zero _, fun g h => by simp only [chi_add, Complex.ofReal_mul]⟩

theorem chi_basis (i : ℕ) (ω : BoolDual) :
    chi (Finsupp.single i 1) ω = sgn (ω i) := by
  rw [chi,pairBit,Finsupp.sum_single_index (zero_mul _),one_mul]

theorem chi_inj : Function.Injective (fun ω : BoolDual => fun g => (chi g ω : ℂ)) := by
  intro ω η e
  funext i
  have he := congrFun e (Finsupp.single i 1)
  simp only [chi_basis,Complex.ofReal_inj] at he
  rcases cases_bit (ω i) with h|h <;> rcases cases_bit (η i) with h'|h'
  · exact h.trans h'.symm
  · norm_num [h,h'] at he
  · norm_num [h,h'] at he
  · exact h.trans h'.symm

theorem char_representation {u : BoolGroup → ℂ} (hu : IsBoolChar u) :
    ∃! ω : BoolDual, u = fun g => (chi g ω : ℂ) := by
  have hz (g : BoolGroup) : ∃ b : Bit, u g = (sgn b : ℂ) := by
    have e : u g ^ 2 = 1 := by
      rw [sq,← hu.2, ← show (0 : BoolGroup) = g+g from by ext; simp,hu.1]
    rcases sq_eq_one_iff.mp e with he|he
    · exact ⟨0,by simp [he]⟩
    · exact ⟨1,by simp [he]⟩
  choose ω hω using fun i => hz (Finsupp.single i 1)
  have he : u = fun g => (chi g ω : ℂ) := by
    funext g
    induction g using Finsupp.induction_linear with
    | zero => exact hu.1.trans (boolean_phases.zero ω).symm
    | add g h ig ih => rw [hu.2,ig,ih,chi_add,Complex.ofReal_mul]
    | single i b =>
      rcases cases_bit b with rfl|rfl
      · simp [hu.1,chi]
      · rw [chi_basis,hω]
  exact ⟨ω,he,fun η hη => chi_inj (hη.symm.trans he)⟩

end Sharp
