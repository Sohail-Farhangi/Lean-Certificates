module

public import PCoeff.SpotDiagonal
public import PMix.ObservationDiagonal

/-! # Vertical periods modulo the absolute kernel -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Fabric
open PMix.Rauzy PMix.Sectors PMix.Zip Suspend
variable {k : ℕ} {p : Rows (Fin k)} {i j : Fin k} {x z : Fin k → ℝ}
  {d g t u y : ℝ} {A : List (Fin k)}


open PMix.Fixed.Clock Edge
theorem transfer_coord {a b : Fin k → ℤ} {v : Fin k → ℝ} (h : Edge.Separated p z)
    (e : Period.coord z a = Period.coord z b)
    (f : ∀ u w, same p u w → cost v u = cost v w) :
    Period.coord v a = Period.coord v b := by
  rw [← sub_eq_zero,← map_sub] at e ⊢
  obtain ⟨u,w,he⟩ := Edge.linear_word id (a-b)
  have hc (r : Fin k → ℝ) : cost r u - cost r w = Period.coord r (a-b) := by
    change _ = ∑ i, (a-b) i • r i
    simpa only [id_eq,zsmul_eq_mul] using he r
  rw [← hc,sub_eq_zero] at e ⊢
  exact f u w (h u w e)

theorem transfer_height {a b : Fin k → ℤ} (hp : p.Valid) (h : Edge.Separated p z)
    (e : Period.coord z a = Period.coord z b) (x : Fin k → ℝ) :
    Period.coord (height p x) a = Period.coord (height p x) b :=
  transfer_coord h e fun _ _ hh ↦ Edge.roof_eq hp hh _

end Fabric

end PMix.Fixed
