module

public import PMix.RoofTrail

/-! # Reading an itinerary in the integer and limiting charts -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Reversal
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {h x : Row (n+2)} {σ δ : ℝ}

variable {w r : Row (n+2)} {p q : Plane} {l : List (Fin (n+2))}

theorem Trail.sources (V : Stage x h σ) (H : 0 < total h)
    (a : Trail (total h • V.width) (unitHeight h) p l q) :
    source x (total h) p = source x (total h) q := by
  induction a with
  | hit _ => rfl
  | @cross p l i q hi hy _ ih =>
    have he := V.source_return H (sub_nonneg.mpr hy) hi
    rw [add_sub_cancel] at he
    exact he.trans ih

theorem Stage.scan_trail (V : Stage x h σ) (hx : Normalized x) (H : 0 < total h)
    (a : Trail (total h • V.width) (unitHeight h) p l q) :
    V.scan (source x (total h) p) = q := by
  rw [a.sources V H]
  exact (V.scan_source hx H a.ends).1

variable {K : Subfield ℝ} {e : K} {B : Board e (n+1)} (C : B.Rows)

theorem Trail.read (a : Trail B.w B.r p l q) : C.read (C.put p.1 p.2) = q := by
  induction a with
  | hit h =>
    obtain ⟨i,hi,hy⟩ := h
    exact Return.read_piece C hi hy
  | @cross p l i q hi _ _ ih =>
    have he := Return.at_piece C hi (p.2-B.r i)
    rw [add_sub_cancel] at he
    rw [he]
    exact ih

end PMix.Reversal
