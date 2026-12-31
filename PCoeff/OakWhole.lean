module

public import PCoeff.RowBridge

/-! # The length coordinate and the integral skew count -/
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

open Prism.Hinge.Strand Matrix
variable {P W : List (Fin k)}


theorem Run.total' (h : Run p x f n d a) : ∑ i, f i = (n:ℝ) := by
  obtain ⟨U,_,rfl,rfl⟩ := h
  exact Prism.Hinge.Ink.total U

theorem skew_whole (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hi : Function.Injective (fun l : ℕ ↦ (p.iet x)^[l] a))
    (h : follows p x U a b) : Whole (skewSum p U) := by
  have hv : Whole (U.length:ℝ) := ⟨U.length,by simp⟩
  have he := skew_stat hp hx hi h
  rw [show skewSum p U = (U.length:ℝ) - rank (p.iet x) U.length a b -
    rank (p.iet x) U.length (p.iet x a) a by linarith only [he]]
  exact (hv.sub (whole_rank ..)).sub (whole_rank ..)

end Loft
end Relay
end RankBand
end PMix.Fixed
