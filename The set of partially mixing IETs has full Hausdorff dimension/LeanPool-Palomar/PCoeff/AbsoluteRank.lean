module

public import PCoeff.AbsoluteFour
public import PCoeff.AbsoluteInterior

/-! # The absolute dimension is at least four -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Order
open PMix.Rauzy
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l : List (Arrow (Fin k))} {x : Fin k → ℝ} {u : ℝ} {a b i : Fin k}
  {A B V W : List (Fin k)}

open Matrix Finset
open scoped Matrix
variable {j : Fin k} {v : List (Arrow (Fin k))}

open PMix.Fixed.Edge Suspend

variable (h : Axis p a b A B)


include h
theorem Axis.rank_four (he : A ≠ B) (U : Absolute.Frame p) : 4 ≤ U.dim := by
  obtain ⟨i,hi,j,hj,hij⟩ := h.inner_pair he
  let T := (Matrix.toLin' U.cut).comp (fourMap a b i j)
  have ht : Function.Injective T := by
    intro v w hv
    have hz : T (v-w) = 0 := by rw [map_sub,hv,sub_self]
    apply sub_eq_zero.mp
    exact h.four_ker hi hj hij _ (U.cut_zero.mp hz)
  simpa only [Module.finrank_pi,Fintype.card_fin] using LinearMap.finrank_le_finrank_of_injective ht

end Order

end PMix.Fixed
