module

public import PCoeff.MosaicLedger
public import PCoeff.MosaicStride
public import PCoeff.MosaicSmall

/-! # Success for long-label laps on the unexpanded base -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z v τ : Fin k → ℝ} {a b t s d c : ℝ} {i j w : Fin k}
  {A B U V L : List (Fin k)} {m n : ℕ}

variable {G F : Set ℝ}

variable {o : Fin k}


theorem Rail.initial (h : Rail p w) (hx : ∀ i, 0 < x i) (hm : 0 < m)
    (hd : d = m * period p w x) (ha : a ∈ base x) :
    a ∈ good p x (laps w m) (-d) ↔ d ≤ a := by
  have hd' : 0 ≤ d := hd.symm ▸ mul_nonneg (Nat.cast_nonneg _)
    (position_nonneg p.top w hx)
  simp only [good,Set.mem_ofPred_eq,Edge.first,Edge.last,neg_neg,
    max_eq_right (neg_nonpos.mpr hd'),max_eq_left hd',sub_zero,ha,true_and]
  constructor
  · exact fun hh ↦ sub_nonneg.mp hh.1.1
  intro hh
  refine ⟨⟨sub_nonneg.mpr hh,(sub_le_self _ hd').trans_lt ha.2⟩,
    List.replicate m w,?_,h.stride hx ha (sub_nonneg.mpr hh) (by rw [← hd,sub_add_cancel]),?_⟩
  · exact List.ne_nil_of_length_pos (by simpa using hm)
  rw [lap_vector,sub_self]
  exact (row p).map_zero

end Mosaic

end PMix.Fixed
