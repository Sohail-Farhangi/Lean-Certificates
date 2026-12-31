module

public import PCoeff.EdgeTransfer

/-! # Exact score transport through an arbitrary induction step -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Edge
open PMix.Rauzy Suspend PMix.Fixed.Clock Matrix Finset
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z τ : Fin k → ℝ} {a b t : ℝ} {i j : Fin k} {G : Set ℝ}



theorem single_change (h : Step p e q) (hp : p.Valid) (hw : WidthStep e x y)
    (z v : Fin k → ℝ) (s : ℝ) (hz : e.matrix ℝ *ᵥ z ∈ cone p) :
    value p x (e.matrix ℝ *ᵥ z) (e.matrix ℝ *ᵥ v) s - value q y z v s =
      |z e.winner| * (share (good p x (e.matrix ℝ *ᵥ v) s) (off e x y) -
        share (good p x (e.matrix ℝ *ᵥ v) s) (moved q e y)) := by
  rw [value,value,← transfer (h.cuts hp hw) hw h.1 (signed h hp _) (meas_good ..) hz]
  congr 1
  symm
  apply weight_congr (h.valid hp) (h.width_iff.mp hw).1
  intro t ht
  have hx : Widths [e] x y := ⟨y,hw,(h.width_iff.mp hw).1,rfl⟩
  simpa [product] using common (v:=v) (s:=s) (.cons h (.nil _)) hp hx ht

end Edge
end PMix.Fixed
