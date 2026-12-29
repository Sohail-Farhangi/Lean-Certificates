module
public import Covers.DigitWord

/-! The simultaneous exact assertion below the selected lag in Lemma 25.1. -/
@[expose] public section
noncomputable section
namespace Katznelson.FourCopies

namespace Radices
variable (P : Radices)

theorem multiple {i k : ℕ} (h : i ≤ k) : P.place i ∣ P.place k := by
  induction k, h using Nat.le_induction with
  | base => exact dvd_refl _
  | succ k _ ih =>
    rw [place]
    exact dvd_mul_of_dvd_left ih _

/-- The multiplier M is independent of the starting integer and of the
rank under inspection; every smaller mask order dividing M is preserved. -/
theorem before_lag (k : ℕ) {M : ℤ} (hM : 2 ∣ M) (n : ℤ) :
    ∀ i < k, let z := n / P.place i
             let z' := (n + P.place k * M) / P.place i
             lo (P.v i) z' = lo (P.v i) z ∧
             mid (P.v i) (P.Q i) z' = mid (P.v i) (P.Q i) z ∧
             slot (P.v i) (P.Q i) (P.F i) z' = slot (P.v i) (P.Q i) (P.F i) z ∧
             (∀ u v, wt (P.ramp i) (P.v i) (P.Q i) z' u v =
               wt (P.ramp i) (P.v i) (P.Q i) z u v) ∧
             (∀ j q, q ∣ M → q ∣ tag (above (P.v i) (P.Q i) (P.F i) z') j -
               tag (above (P.v i) (P.Q i) (P.F i) z) j) := by
  intro i hi
  obtain ⟨b,h⟩ := P.multiple (show i+1 ≤ k from hi)
  have he : n + P.place k * M = n + P.place i * (P.v i * (P.Q i * (P.F i * (b*M)))) := by
    rw [h,place]
    ring
  obtain ⟨hl,hm,hs,_,hw,hq⟩ := quiet_lag (P.ramp i) (P.pos i) (P.hv i) (P.hQ i)
    (P.hF i) (dvd_mul_of_dvd_right hM b) he
  exact ⟨hl,hm,hs,hw,fun j q hq' => hq j q (dvd_mul_of_dvd_right hq' _)⟩

end Radices

end Katznelson.FourCopies
end
