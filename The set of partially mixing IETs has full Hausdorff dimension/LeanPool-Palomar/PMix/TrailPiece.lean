module

public import PMix.RoofTrail

/-! # Stable membership in the moving half-open intervals -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Reversal
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {h x : Row (n+2)} {σ δ : ℝ}

variable {w r : Row (n+2)} {p q : Plane} {l : List (Fin (n+2))}

variable {K : Subfield ℝ} {e : K} {B : Board e (n+1)} (C : B.Rows)

variable {J : Type*} {F : Filter J} {W Rr : J → Row (n+2)} {Z : J → Plane} {i : Fin (n+2)}

theorem fixed_Ico {a b c : ℝ} {u v z : J → ℝ} (fu : Tendsto u F (𝓝 a))
    (fv : Tendsto v F (𝓝 b)) (fz : Tendsto z F (𝓝 c)) (ha : c ≠ a) (hb : c ≠ b) :
    ∀ᶠ j in F, z j ∈ Ico (u j) (v j) ↔ c ∈ Ico a b := by
  rcases ha.lt_or_gt with h | h
  · filter_upwards [fz.eventually_lt fu h] with j hj
    simp [not_le.mpr h,not_le.mpr hj]
  rcases hb.lt_or_gt with k | k
  · filter_upwards [fu.eventually_lt fz h,fz.eventually_lt fv k] with j hj kj
    simp [h.le,hj.le,k,kj]
  filter_upwards [fv.eventually_lt fz k] with j kj
  simp [not_lt.mpr k.le,not_lt.mpr kj.le]

include C in
theorem fixed_piece {u : J → ℝ} {z : ℝ} (fw : Tendsto W F (𝓝 B.w))
    (fu : Tendsto u F (𝓝 z)) (hz : z ∉ K) (i : Fin (n+2)) :
    ∀ᶠ j in F, u j ∈ piece (reversal (n+1)).top (W j) i ↔
      z ∈ piece (reversal (n+1)).top B.w i := by
  have fl := ((Figure.position_cont (reversal (n+1)).top i).tendsto _).comp fw
  have fi := ((continuous_apply i).tendsto _).comp fw
  have he : position (reversal (n+1)).top B.w = B.L := (positions C).1
  refine fixed_Ico fl (fl.add fi) fu ?_ ?_
  · rw [he]; exact fun h ↦ hz (h.symm ▸ B.kL i)
  · rw [he]; exact fun h ↦ hz (h.symm ▸ K.add_mem (B.kL i) (B.kw i))

end PMix.Reversal
