module

public import PCoeff.FlintOrientation

/-! # Reading a coordinate from inequalities on positive widths -/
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


namespace Harbor
open Traverse Traverse.Region
variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {M : List (Arrow (Fin k))}
  {y v : Fin k → ℝ} {N : ℕ}

namespace Flint
open Prism.Hinge.Strand Matrix
variable {w : Fin k} {A B : List (Fin k)} {g : Fin k → ℝ}


theorem coordinate (hh : ∀ z : Fin k → ℝ, (∀ l, 0 < z l) → z i ≤ g ⬝ᵥ z)
    (j : Fin k) : (Pi.single i 1 : Fin k → ℝ) j ≤ g j := by
  by_contra! hc
  let v := g - Pi.single i (1 : ℝ)
  have hn : v j < 0 := sub_neg.mpr hc
  have hv (x : Fin k → ℝ) (hx : ∀ l, 0 < x l) : 0 ≤ v ⬝ᵥ x := by
    unfold v
    rw [sub_dotProduct,single_dotProduct,one_mul]
    exact sub_nonneg.mpr (hh x hx)
  let a : Fin k → ℝ := fun _ ↦ 1
  have ha := hv a (fun _ ↦ zero_lt_one)
  let t := (v ⬝ᵥ a + 1) / (-v j)
  have ht : 0 < t := div_pos (by linarith) (neg_pos.mpr hn)
  have hp (l) : 0 < (a + Pi.single j t : Fin k → ℝ) l := by
    rw [Pi.add_apply]
    by_cases he : l = j
    · rw [he,Pi.single_eq_same]; exact add_pos zero_lt_one ht
    rw [Pi.single_eq_of_ne he,add_zero]; exact zero_lt_one
  have hb := hv _ hp
  rw [dotProduct_add,dotProduct_single] at hb
  have he : t * (-v j) = v ⬝ᵥ a + 1 := div_mul_cancel₀ _ (neg_pos.mpr hn).ne'
  linarith only [hb,he]

end Flint
end Harbor
end RankBand
end PMix.Fixed
