module

public import PCoeff.FabricGrid

/-! # Moving any point to the common base band at a chosen letter -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Fabric
open PMix.Rauzy PMix.Sectors PMix.Zip Suspend
variable {k : ℕ} {p : Rows (Fin k)} {i j : Fin k} {x z : Fin k → ℝ}
  {d g t u y : ℝ} {A : List (Fin k)}

namespace Sheet
variable (B : Sheet k)

open PMix.Sectors.Motion Defect
variable {s v : ℝ}


theorem at_base (q : B.Points) (i : Fin k) :
    ∃ (a b : B.field) (x y : ℝ), x ∈ Ico 0 B.d ∧ y ∈ Ico 0 B.d ∧
      B.H.move a.val (B.V.move b.val q) = B.put (B.L i + x) y := by
  obtain ⟨j,u,hu,v,_,rfl⟩ := B.full q
  let p := B.L j + u
  obtain ⟨a,ha⟩ := shift_inside B.radius_pos (p - B.L i)
  obtain ⟨b,hb⟩ := shift_inside B.radius_pos v
  have he : B.L i + (p - B.L i + a) - p = (a:ℝ) := by ring
  have hh := B.room.flat B.floor p (B.top (⟨(j,u),hu⟩)).property
    (B.L i + (p - B.L i + a))
    (B.top ⟨(i,_),ha.1,ha.2.trans_le (B.room.wide i)⟩).property _ hb
  rw [he] at hh
  refine ⟨a,b,_,_,ha,hb,?_⟩
  rw [B.up]
  exact hh

end Sheet

end Fabric

end PMix.Fixed
