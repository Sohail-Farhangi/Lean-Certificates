module
public import Covers.DigitWord

/-! Quotient increments from higher places are even, with no assumption on the starting integer. -/
@[expose] public section
noncomputable section
namespace Katznelson.FourCopies

namespace Walk
variable {P : Radices} (w : Walk P)

theorem upper (i k : ℕ) : ∃ b : ℤ, 2 ∣ b ∧
    w.lower (i+k) = w.lower i + P.place i * b := by
  induction k generalizing i with
  | zero => exact ⟨0,dvd_zero _,by simp⟩
  | succ k ih =>
    obtain ⟨b,_,h⟩ := ih (i+1)
    refine ⟨w.a i + P.v i * (w.e i + P.Q i * (P.F i * b)),
      dvd_add (w.evenLow i) (dvd_mul_of_dvd_right
        (dvd_add (w.evenHigh i) (dvd_mul_of_dvd_left (P.parity i) _)) _),?_⟩
    rw [show i+(k+1) = i+1+k by omega,h,lower,Radices.place]
    ring

theorem cut {i t : ℕ} (hi : i < t) : ∃ b : ℤ, 2 ∣ b ∧
    w.lower t = w.lower i + P.place i *
      (w.a i + P.v i * (w.e i + P.Q i * (P.F i * b))) := by
  obtain ⟨b,hb,h⟩ := w.upper (i+1) (t-(i+1))
  refine ⟨b,hb,?_⟩
  rw [show i+1+(t-(i+1)) = t by omega,lower,Radices.place] at h
  rw [h]
  ring

end Walk

end Katznelson.FourCopies
end
