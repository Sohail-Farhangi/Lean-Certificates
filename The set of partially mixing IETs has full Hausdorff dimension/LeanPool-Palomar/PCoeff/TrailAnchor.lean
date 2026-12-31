module

public import PCoeff.TrailSpine
public import PCoeff.HingeBand

/-! # Control of the signed coordinates at anchor and opening -/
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
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}

variable {S : Finset (Fin k)}


theorem fan_anchor (L : Fan p i j w) (hz : z ∈ cone p) (hs : 0 ≤ ∑ m, z m)
    (hx : ∀ m, 0 < x m) (hw : 1 < x w) (ht : height p z ⬝ᵥ x ≤ 1) :
    |z i| ≤ 1 ∧ |z w| ≤ 1 := by
  have ha : height p z w ≤ 1 :=
    calc
      _ ≤ height p z w * x w := le_mul_of_one_le_right (height_nn hz _) hw.le
      _ ≤ height p z ⬝ᵥ x := Finset.single_le_sum (f:=fun m ↦ height p z m * x m)
        (fun m _ ↦ mul_nonneg (height_nn hz _) (hx m).le) (Finset.mem_univ w)
      _ ≤ 1 := ht
  refine ⟨by rw [← L.toLoop.height_w z,abs_of_nonneg (height_nn hz _)]; exact ha,?_⟩
  have h := L.toLoop.top_end z
  have h' := L.toLoop.link z
  have he := up_le hz w
  have hf := dn_le hz w
  have hg := hz.2 i
  unfold tip at h h'
  rw [Suspend.up] at he
  rw [dn] at hf hg
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem scale_pin {v : ℝ} (hu : 0 < u) (hb : a ≤ b)
    (hv : v * b ≤ u) (hn : 0 ≤ v) : a/u * v ≤ 1 := by
  rw [div_mul_eq_mul_div,div_le_iff₀ hu,one_mul,mul_comm]
  exact (mul_le_mul_of_nonneg_left hb hn).trans hv

end Strand

end Hinge

end Prism
end PMix.Fixed
