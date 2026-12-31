module

public import PCoeff.AbsoluteWide
public import PCoeff.CoinUniform
public import PCoeff.ReturnData
public import PCoeff.Tail

/-! # The original pressure weights are a bounded family in word length -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Absolute
open PMix.Fixed.Suspend PMix.Rauzy PMix.Window Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {x y z : Fin k → ℝ} {t : ℝ} {i j : Fin k}

variable {s : Finset (Fin k)}

namespace Frame
variable (B : Frame p)

open PMix.Wedge

open PMix.Fixed.Order PMix.Fixed.Return PMix.Marker
variable {a b : Fin k} {L R : List (Fin k)} {A J : List (Arrow (Fin k))} (C : Cut p A J)


open PMix.Fixed.Pressure

theorem return_bulk {a₀ : ℝ} (D : Margin p A J a₀) :
    ∃ h : ℝ, Coin.Bulk (gauge C D) h 1 := by
  obtain ⟨δ,_,h,_⟩ := C.constants
  have hd := h.positive
  refine ⟨(1/2)/(1+δ⁻¹^k),by positivity,one_pos,fun n ↦ ?_,fun n ↦ ?_⟩
  · rw [Coin.all]
    exact (pressureFloor C D h n).le
  rw [Coin.all]
  exact pressureCeiling C D n

end Frame

end Absolute

end PMix.Fixed
