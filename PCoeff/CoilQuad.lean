module

public import PCoeff.CoilEntry
public import PCoeff.CoilNorm

/-! # Quadratic evaluation on the active sublist -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

variable {a b c d e : Fin k} {C D E F : List (Fin k)}


namespace Coil
variable {P Q X Y L R M N : List (Fin k)}

variable {n m : ℕ} {J K P₁ P₂ Q₁ Q₂ : List (Fin k)}

open PMix.Fixed.RankBand.Relay.Loft.Reflected
variable {v : Fin k → ℝ}

open PMix.Fixed.RankBand.Relay PMix.Window


theorem Spine.restrict_B (h : Spine p L) (hp : p.Valid) (hv : height p v = 0) :
    Loft.B (upper p) v v = Loft.B (pw p.top) v v := by
  unfold Loft.B dotProduct
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ L
  · apply congrArg (fun t : ℝ ↦ t * v i)
    simp only [Matrix.vecMul,dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ L
    · rw [h.entry hp hj hi]
    rw [h.outside v hv j hj,zero_mul,zero_mul]
  rw [h.outside v hv i hi,mul_zero,mul_zero]

theorem Spine.quad (h : Spine p L) (hp : p.Valid) (hv : height p v = 0)
    (hu : |∑ i, v i| = 1) :
    2 * Loft.Q (upper p) v = 2 * (∑ i, v i) + L.length - 1 := by
  have he (i : Fin k) :
      2 * (position p.top v i * v i) + v i * v i = (∑ j, v j) * v i := by
    by_cases hi : i ∈ L
    · rw [← h.step hp hv hi]
      ring
    simp [h.outside v hv i hi]
  have hh := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin k)) = Finset.univ)
    (fun i _ ↦ he i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,h.norm hp hv hu,
    ← sq (∑ i, v i),← sq_abs,hu,one_pow] at hh
  rw [Loft.Q,h.restrict_B hp hv,Loft.B,pw_vec,dotProduct]
  linarith only [hh]

end Coil
end Hinge
end Prism
end PMix.Fixed
