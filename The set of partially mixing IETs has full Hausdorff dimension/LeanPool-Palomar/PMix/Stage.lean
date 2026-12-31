module

public import PMix.NestedReturn
public import PMix.ReturnSpread
public import PMix.Initial
public import PMix.Regular

/-! # A normalized even-order tower at a single induction stage -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.SectionMap Matrix Set
open scoped Matrix
namespace PMix.Rauzy

theorem itinerary_real {k : ℕ} (l : List (Arrow (Fin k))) (i : Fin k) :
    ((itinerary l i).length : ℝ) = ((1 : Row k) ᵥ* product ℝ l) i := by
  have he := congrArg (Int.cast : ℤ → ℝ) (itinerary_height l i)
  simpa only [Int.cast_natCast,Int.cast_sum,cast_product,vecMul,dotProduct,Pi.one_apply,
    one_mul] using he

end PMix.Rauzy
namespace PMix.Reversal

variable {n : ℕ} {δ σ : ℝ} {x h : Row (n+2)}

structure Stage (x h : Row (n+2)) (σ : ℝ) where
  word : List (Arrow (Fin (n+2)))
  width : Row (n+2)
  path : Walk (evenRows n) word (reversal (n+1))
  cut : Widths word x width
  height : h = (1 : Row (n+2)) ᵥ* product ℝ word
  inside : Spread width σ

namespace Stage
variable (U : Stage x h σ)

theorem length (i : Fin (n+2)) : ((itinerary U.word i).length : ℝ) = h i := by
  exact (itinerary_real U.word i).trans (congrFun U.height.symm i)

theorem positive (i : Fin (n+2)) : 0 < U.width i := (U.path.width_iff.mp U.cut).1 i

theorem area (hx : Normalized x) : h ⬝ᵥ U.width = 1 := by
  refine (congrArg (fun v ↦ v ⬝ᵥ U.width) U.height).trans ?_
  rw [← Matrix.dotProduct_mulVec,← (U.path.width_iff.mp U.cut).2]
  simpa [dotProduct] using hx.2

theorem le_total (i : Fin (n+2)) : U.width i ≤ total U.width :=
  Finset.single_le_sum (fun j _ ↦ (U.positive j).le) (Finset.mem_univ _)

theorem area_le (hx : Normalized x) (hd : Direction δ h) :
    1 ≤ total h * total U.width := by
  rw [← U.area hx,show total h = ∑ i, h i from rfl,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (U.le_total i) (hd.nonneg i)

theorem le_area (hx : Normalized x) (hd : Direction δ h) :
    δ * total h * total U.width ≤ 1 := by
  rw [← U.area hx,show total U.width = ∑ i, U.width i from rfl,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hd.spread i) (U.positive i).le

end Stage
end PMix.Reversal
