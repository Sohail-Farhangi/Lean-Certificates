module

public import PCoeff.FabricRoute
public import PCoeff.EdgeInvariant

/-! # Separation is intrinsic to the physical suspension -/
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
variable (F : Route B T c h)


open Edge PMix.Fixed.Clock
include F

theorem free :
    Separated B.row (height B.row B.z) ↔ Separated T.row (height T.row T.z) := by
  obtain ⟨l,hl,_,he⟩ := F.height_path
  have ht (B : Sheet k) : B.r = height B.row B.z := funext fun i ↦ (Defect.height_roof _ _ _).symm
  rw [ht,ht] at he
  rw [separated_iff hl B.valid,← he]
  have hk (u w : List (Fin k)) :
      cost (h • height T.row T.z) u = cost (h • height T.row T.z) w ↔
      cost (height T.row T.z) u = cost (height T.row T.z) w := by
    rw [cost,cost,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]
    exact ⟨mul_left_cancel₀ F.high.ne',congrArg (h * ·)⟩
  simp only [Separated,hk]

end Route

end Fabric

end PMix.Fixed
