module

public import PCoeff.GateColumn
public import PCoeff.GatePair
public import PCoeff.GateSlab

/-! # A sign certificate on the free suffix excludes a thin slab -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Window.Gate

open PMix.Tree PMix.Wedge Matrix Finset Real
open scoped Matrix Classical
variable {k : ℕ} {ι : Type*} {A : ι → Square k} {x y z v : Row k} {M : Square k}
  {B δ a t c : ℝ} {m n j d : ℕ}


theorem escape [NeZero k] (hd : 0 < δ) (hx : Direction δ x)
    (hu : Admissible δ M) (hs : Stretch B M) {W : Square k} (hv : Slab W z v)
    (hl : 4 * k * B^2 < δ * (|t| * total (x ᵥ* M)) * second W)
    (hz : ‖z - (t • (x ᵥ* M)) ᵥ* W‖ ≤ 1) : ¬ Signed (M *ᵥ v) := by
  intro hg
  have hp := hs.pos
  have hh := hv.2 _ hz
  rw [smul_dotProduct,smul_eq_mul,abs_mul,← Matrix.dotProduct_mulVec] at hh
  have hm : |t| * (δ * total x * ‖M *ᵥ v‖) ≤ 2 :=
    (mul_le_mul_of_nonneg_left (real_gap hd hx hg) (abs_nonneg _)).trans hh
  have ht := hx.pos
  have ha := (hx.image hu).pos
  apply hl.not_ge
  calc
    _ ≤ δ * (|t| * (B * total x)) * (2 * (k * B * ‖M *ᵥ v‖)) := by
      apply (mul_le_mul_of_nonneg_left hv.1 (show 0 ≤ δ * (|t| * total (x ᵥ* M)) by positivity)).trans
      exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hs.grows _ hx.nonneg) (abs_nonneg _)) hd.le)
        (mul_le_mul_of_nonneg_left (inverse_col hu.unit hs _) (by norm_num)) (by positivity)
        (by positivity)
    _ = (2 * k * B^2) * (|t| * (δ * total x * ‖M *ᵥ v‖)) := by ring
    _ ≤ (2 * k * B^2) * 2 := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by ring

end PMix.Window.Gate
