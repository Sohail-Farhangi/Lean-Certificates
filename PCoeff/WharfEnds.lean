module

public import PCoeff.WharfWindow
public import PCoeff.MoorExtremes

/-! # The terminal coordinate and exterior sum estimates -/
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

open Dock Return PMix.Marker Radial
variable {R : ℝ} {E J : List (Arrow (Fin k))} {H : Block p E J 1}



namespace Basin
open Cavity Plume
variable {D : ProbeSpace k} {P : Module.End ℝ (Space k)} {Q : Space k}

namespace Moor
variable {G : Set (Joint k)} {Y V₀ : Space k} {S : Finset (Fin k)} {K : ℝ}

namespace Loch
variable {I F Z H₀ : Finset (Fin k)} {b₀ B₀ : ℝ}

namespace Point
variable {B₁ B₂ : List (Fin k)}

open Defect.Riding.Sea.Shoal
variable {D₁ : List (Fin k)}

namespace Wharf
variable (hwf : Wharf p i j A B C D₁)
include hwf


theorem ends (hz : z ∈ cone p) :
    |z i| ≤ height p z i + height p z j ∧ |z j| ≤ height p z i + height p z j ∧
    |gather (outer i j) z| ≤ height p z i + height p z j :=
  extremes hwf.valid hz ⟨_,hwf.top⟩ ⟨_,hwf.bot⟩ hwf.different

theorem except (hz : z ∈ cone p) (hm : m ∈ outer i j) : |z m| ≤ height p z m :=
  interior_bound hwf.valid hz ⟨_,hwf.top⟩ ⟨_,hwf.bot⟩ hm

omit hwf in
theorem row_height (hx : ∀ m, 0 < x m) (hz : z ∈ cone p) (_hd : 0 < d)
    (hi : d ≤ x i) (hj : d ≤ x j)
    (hh : height p z ⬝ᵥ x ≤ 1) :
    (height p z i + height p z j)*d ≤ 2 := by
  have aux (n) (hn : d ≤ x n) : height p z n * d ≤ 1 :=
    (mul_le_mul_of_nonneg_left hn (height_nn hz n)).trans
      ((Finset.single_le_sum (f:=fun m ↦ height p z m * x m)
        (fun m _ ↦ mul_nonneg (height_nn hz m) (hx m).le) (Finset.mem_univ n)).trans hh)
  rw [add_mul]
  exact (add_le_add (aux i hi) (aux j hj)).trans_eq one_add_one_eq_two

end Wharf
end Point

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
