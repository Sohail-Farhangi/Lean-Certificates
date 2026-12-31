module

public import PCoeff.BackCross

/-! # Outer length of a sweep at the right ends -/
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

open Prism.Hinge Prism.Hinge.Strand
variable {G : Set ℝ} {A : List (Fin k)}

variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {y X v τ : Fin k → ℝ} {K : ℝ}


namespace Tide
open Prism

open Harbor Traverse Traverse.Region
variable {M N : ℕ} {S : Set ℝ}

namespace Back


theorem right_cost (hp : p.Valid) (hx : ∀ i, 0 < x i) (hd : 0 ≤ d) (n : ℕ) :
    volume.real (sweep (p.iet x) (base x) (ends p x d) n) ≤
    d + volume.real (sweep (p.iet x) (base x) (near p x d) n) := by
  let B := sweep (p.iet x) (base x) (near p x d) n
  let V := (fun a ↦ a+d) ⁻¹' B
  have hf : volume V ≠ ∞ := by
    rw [show volume V = volume B from measure_preimage_add_right _ _ _]
    exact measure_ne_top_of_subset (sweep_sub ..) (finite_base x)
  refine (measureReal_mono (compare hp hx hd n) (measure_union_lt_top
    measure_Ico_lt_top hf.lt_top).ne).trans ((measureReal_union_le _ _).trans_eq ?_)
  rw [Real.volume_real_Ico,sub_sub_cancel,max_eq_left hd]
  simp only [measureReal_def,measure_preimage_add_right]

theorem right_sweep (hp : p.Valid) (hx : ∀ i, 0 < x i) (s : ℝ) (f : Fin k → ℝ) (n : ℕ) :
    volume.real (sweep (p.iet x) (base x) (ends p x |s|) n) ≤
      (|s|+volumeLoss p x f s) + n * rim p x f s := by
  rw [add_assoc]
  exact (right_cost hp hx (abs_nonneg _) n).trans (add_le_add le_rfl (rim_sweep hp hx s f n))

end Back

end Tide
end RankBand
end PMix.Fixed
