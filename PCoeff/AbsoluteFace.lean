module

public import PCoeff.AbsoluteBright
public import PCoeff.AbsoluteProject

/-! # A fixed positive left factor on the quotient -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Absolute
open PMix.Fixed.Suspend PMix.Rauzy PMix.Window Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {x y z : Fin k → ℝ} {t : ℝ} {i j : Fin k}

variable {s : Finset (Fin k)}

namespace Frame
variable (B : Frame p)


def Lit (l : List (Arrow (Fin k))) := ∀ i j, 0 < (B.cut * product ℝ l) i j

theorem lit (h : Bright B l) (hv : ∀ i j, 0 < product ℝ v i j) : B.Lit (l++v) := by
  intro i j
  have hx : ∀ a, 0 < (product ℝ v).col j a := fun a ↦ hv a j
  have he := h _ hx (B.idx i) (B.idx_mem i)
  have ht : 0 < (B.cut *ᵥ (product ℝ l *ᵥ (product ℝ v).col j)) i := by
    rw [B.cut_apply,B.inc_row]
    exact he
  rw [← mulVec_single_one,mulVec_mulVec,mulVec_mulVec,mulVec_single_one] at ht
  rw [product_append,← Matrix.mul_assoc]
  exact ht

end Frame

end Absolute

end PMix.Fixed
