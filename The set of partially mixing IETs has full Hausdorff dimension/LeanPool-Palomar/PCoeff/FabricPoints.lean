module

public import PCoeff.FabricVertical
public import PCoeff.FabricGlue

/-! # Horizontal and vertical motions on the same set of points -/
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

abbrev Points := B.upMap.Phase

def swap : B.acrossMap.Phase ≃ B.Points where
  toFun p :=
    ⟨(⟨(p.val.1.val.1,p.val.2),p.property⟩,p.val.1.val.2),p.val.1.property⟩
  invFun p :=
    ⟨(⟨(p.val.1.val.1,p.val.2),p.property⟩,p.val.1.val.2),p.val.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def H := (RoofMap.realize B.swap).flow
def V := (RoofMap.realize (R := B.upMap) (Equiv.refl B.Points)).flow

def basePoint (x : ℝ) : Ico 0 B.W :=
  if h : x ∈ Ico (0:ℝ) B.W then ⟨x,h⟩ else ⟨0,le_rfl,
    Finset.sum_pos (fun i _ ↦ B.pos i) ⟨B.a,Finset.mem_univ _⟩⟩

def put (x y : ℝ) : B.Points :=
  (RoofMap.realize (R := B.upMap) (Equiv.refl B.Points)).put (B.top.symm (basePoint (B:=B) x)) y

def read (p : B.Points) := ((B.top p.val.1).val,p.val.2)

theorem up (x y b : ℝ) : B.V.move b (B.put x y) = B.put x (y+b) :=
  RoofMap.Drawing.on_put _ _ _ _


end Sheet

end Fabric

end PMix.Fixed
