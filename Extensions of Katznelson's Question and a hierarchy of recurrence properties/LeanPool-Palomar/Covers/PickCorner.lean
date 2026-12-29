module
public import Covers.ParityMatch

/-! The unique upper or lower representative in the prescribed parity class. -/
@[expose] public section
noncomputable section
namespace Katznelson.FourCopies

def pick (z i : ℤ) : ℤ := (i-z) % 2

theorem pick_corner (z i : ℤ) : Corner (pick z i) := by
  unfold Corner pick
  omega

theorem by_parity (z i : ℤ) : (z + pick z i) % 2 = i % 2 := by
  unfold pick
  omega

theorem aligned {x y a k q b : ℤ}
    (hy : y = x + (a+k) - q*b) (he : 2 ∣ a) (hq : 2 ∣ q) (i : ℤ) :
    (pick x i - (k + pick y i)) % 2 = 0 := by
  have hqb : 2 ∣ q*b := dvd_mul_of_dvd_left hq _
  have hx := by_parity x i
  have hi := by_parity y i
  omega

theorem lifted {x y a k : ℤ} (hy : y = x + (a+k)) (he : 2 ∣ a) (i : ℤ) :
    (pick x i - (k + pick y i)) % 2 = 0 := by
  have hx := by_parity x i
  have hi := by_parity y i
  omega

end Katznelson.FourCopies
end
