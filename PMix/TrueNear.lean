module

public import PMix.TrailTimes
public import PMix.Near

/-! # A common floor gives a genuine return within one mesh -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Reversal
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {h x : Row (n+2)} {σ δ : ℝ}

namespace Stage
variable (V : Stage x h σ) {p q : Plane} {i : Fin (n+2)} {m : ℕ}

theorem returned (H : 0 < total h) {k : ℕ} {l : List (Fin (n+2))}
    (hp : p.1 ∈ piece (reversal (n+1)).top (total h • V.width) i)
    (hy : p.2 ∈ Ico 0 (unitHeight h i))
    (hq : q.1 ∈ piece (reversal (n+1)).top (total h • V.width) i)
    (he : q.2 = p.2)
    (a : Trail (total h • V.width) (unitHeight h) (p.1,p.2+(total h)⁻¹*k) l q) :
    (source x (total h) p).1 ∈ nearSet (exchange (evenOrder n) x) k (total V.width) := by
  have hs := a.sources V H
  rw [source_shift _ H hy.1] at hs
  have xu := (piece_smul (a := (reversal (n+1)).top) (y := V.width) (i := i)
    (t := (total h)⁻¹*p.1) H).mp
    (by rw [mul_inv_cancel_left₀ H.ne']; exact hp)
  have xv := (piece_smul (a := (reversal (n+1)).top) (y := V.width) (i := i)
    (t := (total h)⁻¹*q.1) H).mp
    (by rw [mul_inv_cancel_left₀ H.ne']; exact hq)
  have yu : total h*p.2 ∈ Ico 0 (h i) := by
    refine ⟨mul_nonneg H.le hy.1,?_⟩
    have ha := mul_lt_mul_of_pos_left hy.2 H
    simpa [unitHeight,mul_inv_cancel_left₀ H.ne'] using ha
  have hu := V.flat_shift (p := ((total h)⁻¹*q.1,0)) (q := ((total h)⁻¹*p.1,0))
    xv xu (V.floor_short yu).le
  change dist (toss x k (source x (total h) p)).1 (source x (total h) p).1 ≤ _
  rw [hs,Real.dist_eq]
  simp only [source,flatten,he]
  rw [hu, abs_le]
  change _ ∈ Ico _ _ at xu xv
  exact ⟨by linarith [xu.2,xv.1,V.le_total i], by linarith [xv.2,xu.1,V.le_total i]⟩

end Stage
end PMix.Reversal
