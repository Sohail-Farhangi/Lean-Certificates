module

public import PCoeff.BeamNet
public import PCoeff.BeamStrip

/-! # Any point arriving in the tower in bounded time has a controlled exception -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



namespace Defect
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X] {μ : Measure X} [IsFiniteMeasure μ]
  {W : Axes μ} {k : ℕ} {p : Rows (Fin k)} {x z : Fin k → ℝ} {i j : Fin k}
  {d K M s t a b u v y : ℝ} {P : ℝ → ℝ → X}


namespace Beam
open PMix.Sectors
variable {n : ℕ} {h g c : ℝ} {hm : Measurable (Function.uncurry P)}


variable {N m : ℕ} {q : X}

omit [IsFiniteMeasure μ] [MeasurableEq X] in
theorem terminal (Z : Floor W p x z d P) (hs : 0 < |s|)
    (hx : |p.jump x i| + |s| ≤ x i)
    (hn : |p.jump x i| + N*|p.jump x i| ≤ n * |s|)
    (hu : u ∈ Ico 0 (x i)) (hy : y ∈ Ico 0 (height p z i))
    (hm : m ≤ N) (he : W.V.move (m*height p z i) q = P (L p x i+u) y)
    (hf : q ∈ miss W (p.jump x i) (height p z i)) :
    q ∈ net W s (p.jump x i) (height p z i) n N := by
  by_contra hh
  have hb (j : ℕ) (hj : j ≤ m) :
      W.H.move (j*(-p.jump x i)) (P (L p x i+u) y) ∉ miss W (p.jump x i) (height p z i) := by
    have ho := outside hh hm j (hj.trans hm)
    rw [he] at ho
    exact fun ht ↦ ho (cover Z hs hx hn ⟨strip hu hy Z (hj.trans hm),ht⟩)
  exact hb m le_rfl ((rewind _ he hb) ▸ hf)

end Beam
end Defect
end PMix.Fixed
