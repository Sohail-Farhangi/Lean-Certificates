module

public import PCoeff.BankWeighted
public import PCoeff.MosaicBounds

/-! # The same integral multiplier in both directions -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Traverse
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock Matrix
open scoped Matrix Classical
variable {k n m : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {i j o w : Fin k}
  {x y z f τ : Fin k → ℝ} {A B U : List (Fin k)}
  {a b c d s t u : ℝ} {G F : Set ℝ}

namespace Bank
open Prism Region
variable {D T K E R : ℝ} {h g : Fin k → ℝ}


open PMix.Fixed.Order
theorem period (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hm : multiple q (undo l f) i) (z : Fin k → ℝ) :
    ∃ m : ℕ, 0 < m ∧ p.jump x ⬝ᵥ f = (m:ℝ) * q.jump y i ∧
      height p z ⬝ᵥ f = (m:ℝ) * height q (undo l z) i := by
  obtain ⟨m,hm,hv⟩ := hm
  have he : height q (undo l f - (m:ℝ) • atom i) = 0 := by
    change row q _ = 0
    rw [map_sub,map_smul,sub_eq_zero,show atom i = Pi.single i (1:ℝ) by ext; simp [atom,Pi.single_apply]]
    exact hv
  refine ⟨m,hm,?_,?_⟩
  · have hj := transport_jump h hp y (undo l f)
    rw [← (h.width_iff.mp hw).2,cancel h,jump_eq (h.valid hp) he,dotProduct_smul,
      Mosaic.dot_atom,smul_eq_mul] at hj
    exact hj
  have ht := transport_area h hp (undo l f) z
  rw [cancel h,roof_eq (h.valid hp) he,dotProduct_smul,Mosaic.dot_atom,smul_eq_mul] at ht
  exact ht

end Bank

end Traverse
end PMix.Fixed
