module

public import PCoeff.FabricCalibrate
public import PMix.ZipSlice

/-! # Following a return itinerary to any of its levels -/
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


theorem Sheet.in_piece (B : Sheet k) (p : B.Points) :
    (B.read p).1 ∈ piece B.row.top B.w p.val.1.val.1 :=
  ⟨le_add_of_nonneg_right p.val.1.property.1,add_lt_add_right p.val.1.property.2 _⟩

namespace Route

theorem travel (hl : Walk B.row l T.row) (hw : Widths l B.w w)
    (hu : u ∈ piece T.row.top w i) (k : ℕ) (hk : k ≤ (itinerary l i).length)
    (y : ℝ) : B.put u (spanLen ((itinerary l i).take k) B.r + y) =
      B.put ((B.row.iet B.w)^[k] u) y := by
  induction k generalizing y with
  | zero => simp [spanLen]
  | succ k ih =>
    have h₀ : k < (itinerary l i).length := hk
    have h := (hl.excursion B.valid hw hu).labels k h₀
    rw [List.take_succ_eq_append_getElem h₀,spanLen_append,add_assoc]
    have hs (j : Fin _) : spanLen [j] B.r = B.r j := by simp [spanLen]
    have hr : B.r = height B.row B.z := funext fun j ↦ (Defect.height_roof _ _ _).symm
    rw [hs,ih (by omega),Function.iterate_succ_apply',congrFun hr _,B.floor.first_return h]


end Route

end Fabric

end PMix.Fixed
