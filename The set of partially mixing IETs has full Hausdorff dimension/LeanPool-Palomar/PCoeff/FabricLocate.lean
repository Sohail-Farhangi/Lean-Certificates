module

public import PCoeff.FabricBack
public import PCoeff.FabricTravel

/-! # The level containing an unwrapped point -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Fabric
open PMix.Rauzy PMix.Sectors PMix.Zip Suspend
variable {k : ℕ} {p : Rows (Fin k)} {i j : Fin k} {x z : Fin k → ℝ}
  {d g t u y : ℝ} {A : List (Fin k)}

variable {X : Type*} {P : ℝ → ℝ → X} {H : Motion X} {c h : ℝ}
  {l : List (Arrow (Fin k))} {q : Rows (Fin k)} {w : Fin k → ℝ}

open scoped Matrix
variable {B T U : Sheet k}

namespace Route

theorem word_height (l : List (Arrow (Fin k))) (r : Fin k → ℝ)
    (i : Fin k) : spanLen (itinerary l i) r = (r ᵥ* product ℝ l) i := by
  rw [spanLen,sum_visits]
  simp only [itinerary_visits,cast_product]
  rfl

theorem locate (hh : 0 < h) (hc : 0 < c) (hl : Walk B.row l T.row)
    (hw : Widths l B.w (c • T.w)) (hr : h • T.r = B.r ᵥ* product ℝ l)
    (p : T.Points) :
    ∃ i k, k < (itinerary l i).length ∧
      c * (T.read p).1 ∈ piece T.row.top (c • T.w) i ∧
      B.read (back B T c h p) =
        ((B.row.iet B.w)^[k] (c * (T.read p).1),
          h*(T.read p).2 - spanLen ((itinerary l i).take k) B.r) := by
  let i := p.val.1.val.1
  have hi := (piece_smul hc).mpr (T.in_piece p)
  have hp : (T.read p).2 ∈ Ico 0 (T.r i) := p.property
  have hs : h*(T.read p).2 ∈ Ico 0 (spanLen (itinerary l i) B.r) := by
    rw [word_height,← hr]
    exact ⟨mul_nonneg hh.le hp.1,mul_lt_mul_of_pos_left hp.2 hh⟩
  obtain ⟨k,hk,hy⟩ := PMix.Zip.Return.slice _ _ hs
  refine ⟨i,k,hk,hi,?_⟩
  have hx := (hl.excursion B.valid hw hi).labels k hk
  rw [formula,← B.recover hx hy,← travel hl hw hi k hk.le,add_sub_cancel]


end Route

end Fabric

end PMix.Fixed
