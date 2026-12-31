module

public import PCoeff.HeightDecay
public import PMix.RawCover

/-! # Strictly positive volume of the standard height cone -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Speed
open PMix.Rauzy Matrix Finset
open scoped Matrix
variable {k N : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {W l : List (Arrow (Fin k))} {x y : Fin k → ℝ} {M D K B m : ℝ}


theorem total_pos (k : ℕ) : 0 < total k := by
  let U : Set (Fin k → ℝ) := {z | ∑ i, z i < 1} ∩ ⋂ i, {z | 0 < z i}
  have ho : IsOpen U := by
    refine IsOpen.inter (isOpen_lt (by fun_prop) continuous_const)
      (isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i))
  have hn : U.Nonempty := by
    refine ⟨fun _ ↦ 1/((k:ℝ)+1),?_,mem_iInter.mpr (fun _ ↦ ?_)⟩
    · simp only [Set.mem_ofPred_eq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
        ← mul_div_assoc,mul_one]
      exact (div_lt_one (by positivity)).mpr (by linarith)
    change (0:ℝ) < 1/((k:ℝ)+1)
    positivity
  have hs : U ⊆ cap 1 :=
    fun z hz ↦ (cap_one z).mpr ⟨fun i ↦ mem_iInter.mp hz.2 i,le_of_lt hz.1⟩
  exact ENNReal.toReal_pos ((ho.measure_pos volume hn).trans_le (measure_mono hs)).ne'
    (tall_one k).cap_finite

end Speed

end PMix.Fixed
