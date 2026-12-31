module

public import PCoeff.CordPlain

/-! # Recording a permitted route on a changed row order -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic PMix.Fixed.Prism.Hinge.Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

namespace Cord
variable {g h m n : Fin k} {D E W A₁ A₂ : List (Fin k)}
variable {d₀ d₁ : Fin k → Fin k → Prop}

open Defect.Riding Defect.Riding.Ports


variable {P : ℝ → Prop}

def Guide (p q : Rows (Fin k)) (z : Fin k → ℝ) (P : ℝ → Prop) (U : List (Fin k)) :=
  ∀ i ∈ U, ∀ j a, Next p z i j a → (P (a-z i) ∧ After q.bottom i j) ∨ After q.top i j

theorem Guide.tail (H : Guide p q z P (i::U)) : Guide p q z P U :=
  fun _ h ↦ H _ (List.mem_cons_of_mem _ h)

theorem Guide.follows (H : Guide p q z P U) (h : Sail p z i a U j) :
    Path (Along q) i U j := by
  induction h with
  | stay => exact .stop _
  | step hn _ ih =>
    refine .step ?_ (ih H.tail)
    exact (H _ List.mem_cons_self _ _ hn).symm.imp_right And.right

theorem remainder (he : After W i m)
    (hu : vector (i::U) = vector (prior j W) - vector (prior i W)) :
    vector U = vector (prior j W) - vector (prior m W) := by
  rw [step_row he,point,← vector_one]
  rw [cons_vector] at hu
  exact add_left_cancel (a:=vector [i]) (hu.trans (by abel))

end Cord

end Strand

end Hinge

end Prism
end PMix.Fixed
