module

public import PCoeff.HingePlus
public import PCoeff.PieceVolume

/-! # Jacobian for shrinking all but two coordinates -/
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


def factors (i w : Fin k) (s : ℝ) (m : Fin k) :=
  if m ∉ ({i,w} : Finset (Fin k)) then s else 1

def pinch (i w : Fin k) (s : ℝ) := Matrix.toLin' (diagonal (factors i w s))

theorem pinch_at (i w : Fin k) (s : ℝ) (z : Fin k → ℝ) (m : Fin k) :
    pinch i w s z m = if m ∈ ({i,w} : Finset (Fin k)) then z m else s * z m := by
  rw [pinch,Matrix.toLin'_apply,Matrix.mulVec_diagonal]
  by_cases h : m ∈ ({i,w} : Finset (Fin k)) <;> simp only [factors,h,↓reduceIte,not_true,
    not_false_eq_true,one_mul]

theorem pinch_volume (h : i ≠ w) (hs : 0 ≤ s) (E : Set (Fin k → ℝ)) :
    volume (pinch i w s '' E) = ENNReal.ofReal (s^(k-2)) * volume E := by
  have hn : Finset.univ.filter (fun m ↦ m ∉ ({i,w} : Finset (Fin k))) =
      ({i,w} : Finset (Fin k))ᶜ := by ext; simp
  rw [Measure.addHaar_image_linearMap,pinch,LinearMap.det_toLin',Matrix.det_diagonal]
  simp only [factors]
  rw [← Finset.prod_filter,Finset.prod_const,hn,Finset.card_compl,Fintype.card_fin,
    Finset.card_pair h,abs_of_nonneg (by positivity : 0 ≤ s^(k-2))]

theorem pinch_eq (i w : Fin k) (s : ℝ) (z : Fin k → ℝ) :
    pinch i w s z = s • z + (1-s) • select i w z := by
  funext m
  rw [pinch_at,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,select]
  split <;> ring

end Hinge

end Prism
end PMix.Fixed
