module

public import PCoeff.LoftSplit
public import PCoeff.LoftUnit

/-! # The number of labels controls the primitive parity -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed





namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}


namespace Relay
variable {j o h : ℕ} {g v : Fin k → ℝ} {e : ℝ}


namespace Loft
variable {α β : ℝ} {M N : ℕ}

open PMix.Window PMix.Fixed.Absolute.Frame Matrix
variable {w : Fin k} {A : Matrix (Fin k) (Fin k) ℝ}

namespace Reflected
variable {L R : List (Fin k)} {j : Fin k}


theorem quadratic (hp : p.Valid) (hr : p.bottom = p.top.reverse)
    (hv : Suspend.height p v = 0) (hu : |∑ i, v i| = 1) :
    2 * Q (pw p.top) v = 2 * (∑ i, v i) + k - 1 := by
  have he (i : Fin k) : 2 * (position p.top v i * v i) + 1 = (∑ j, v j) * v i := by
    rw [← step hp hr hv i,add_mul,add_mul,mass_sq hp hr hv hu i]
    ring
  have hh := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin k)) = Finset.univ) (fun i _ ↦ he i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_const,
    nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,mul_one,← sq (∑ i, v i),← sq_abs,hu,one_pow] at hh
  rw [Q,B,pw_vec,dotProduct]
  linarith only [hh]

end Reflected
end Loft
end Relay
end RankBand
end PMix.Fixed
