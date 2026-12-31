module

public import PCoeff.CompassAhead

/-! # Sign assignments on the two sides of a reflection -/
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

namespace PrismPair
variable {L J : ℝ}


open scoped Classical

def wind (p : Rows (Fin k)) (x : Fin k → ℝ) (L t : ℝ) : ℝ :=
  if Ahead p x (L-2*t) then 1 else if 2*t = L ∨ Ahead p x (2*t-L) then -1 else 0

theorem wind_bounds (p : Rows (Fin k)) (x : Fin k → ℝ) (L t : ℝ) :
    wind p x L t ∈ Icc (-1:ℝ) 1 := by
  unfold wind
  split_ifs <;> constructor <;> norm_num

theorem Ahead.direct (hu : Ahead p x (L-2*t)) : wind p x L t = 1 :=
  ite_eq_left hu

theorem wind_global (h₀ : ¬ Ahead p x 0) (ht : 2*t = L) :
    wind p x L t = -1 := by
  rw [wind,sub_eq_zero.mpr ht.symm,ite_eq_right h₀,ite_eq_left (Or.inl ht)]

theorem Ahead.back (h₀ : ¬ Ahead p x 0) (hb : Ahead p x (2*t-L)) :
    wind p x L t = -1 := by
  have hn : ¬ Ahead p x (L-2*t) := fun h ↦ h₀ (by simpa using h.add hb)
  rw [wind,ite_eq_right hn,ite_eq_left (Or.inr hb)]

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
