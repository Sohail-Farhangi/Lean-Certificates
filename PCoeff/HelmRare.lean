module

public import PCoeff.HelmLimit
public import PCoeff.BulkScale
public import PCoeff.RayCapture

/-! # Fixed enlargements of the tolerance preserve negligibility -/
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

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}

open Dock Return PMix.Marker
variable {δ : ℝ} {Y₀ : ℝ → Set (Joint k)}

open Shape
variable {β : Bool} {Q : ℝ}

namespace Gate
open Sector Traverse.Twins
variable {E J : List (Arrow (Fin k))}

open Defect Peak PMix.Window
variable {π : Equiv.Perm (Fin k)} {T : Shining π} {g : ℝ}


open Peak.Channeled.Spot Peak.Channeled

variable {H : Block T.row T.L T.R 1} {f b' : Fin k → ℝ}

open Riding.Sea RankBand Traverse
variable {τ : ℝ}

variable {δ' R' : ℝ}

open Basin.Moor
variable {W : List (Fin k)}


namespace Bay
variable {D₁ : List (Fin k)}

open Harbor Flint
namespace Helm
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}


theorem enlarged {F : ℝ → Set (Joint k)} (h : Tendsto (massRatio p E J F)
    (𝓝[>] 0) (𝓝 0)) (hR : 0 < R) :
    Tendsto (massRatio p E J (fun u ↦ F (R*u))) (𝓝[>] 0) (𝓝 0) := by
  have ht := (h.comp (dilate hR)).mul (regular_scale k hR)
  rw [zero_mul] at ht
  refine ht.congr' ?_
  filter_upwards [(dilate hR).eventually unit_small] with u hu
  simp only [Function.comp_apply,massRatio,← mul_div_assoc,
    div_mul_cancel₀ _ (scale_pos k hu).ne']

def rare (T : Shining π) (δ R u : ℝ) :=
  dimVisits T.row T.L T.R δ (R*u)

theorem rare_limit (hk : 4 ≤ k) (hf : Solitary T.row) (hδ : 0 < δ) (hR : 0 < R) :
    Tendsto (massRatio T.row T.L T.R (rare T δ R)) (𝓝[>] 0) (𝓝 0) :=
  enlarged (F:=dimVisits T.row T.L T.R δ)
    (dim_limit T.cut T.standard T.clean (by omega) hf hδ) hR

end Helm

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
