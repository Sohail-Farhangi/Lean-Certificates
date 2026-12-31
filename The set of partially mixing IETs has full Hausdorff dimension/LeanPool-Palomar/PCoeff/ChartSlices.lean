module

public import PCoeff.ReverseThin
public import PCoeff.ForwardPlane

/-! # Both normalizations are bounded transverse slices -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Return
open PMix.Rauzy Pressure Matrix Finset Real
open scoped Matrix
variable {k N n m : ℕ} {r p : Rows (Fin k)} {A J l v : List (Arrow (Fin k))}

variable (C : Cut r A J)

open Radial Radial.Upper PMix.SectionMap
variable {x y z : Space k}

open PMix.Tree PMix.Tree.Branches
variable {a δ c : ℝ}

variable (M : Margin r A J a)

open Suspend PMix.Marker
variable (hs : Standard r) (hc : Clean (A++J))


def normalBound (r : Rows (Fin k)) :=
  max (k:ℝ) ‖(Suspend.total r).toContinuousLinearMap‖

include C in
theorem widthSlice :
    Slice (fun x : slice J ↦ x.val) (normalBound r) 1 where
  hn := C.large.le.trans (le_max_left _ _)
  un := zero_le_one
  bounded i := bound_simplex i.property.2
  across i j a b :=
    (simp_normal _ i.property.2 _ j.property.2 a b).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

include C hs in
theorem reverseSlice :
    Slice (fun x : source r A ↦ x.val) (normalBound r) 1 where
  hn := C.large.le.trans (le_max_left _ _)
  un := zero_le_one
  bounded i := norm_of_base hs (source_base C hs i.property)
  across i j a b := by
    let L := (Suspend.total r).toContinuousLinearMap
    have hu : L i.val = 1 := (source_base C hs i.property).2
    have hv : L j.val = 1 := (source_base C hs j.property).2
    have h := L.le_opNorm (a • i.val - b • j.val)
    rw [map_sub,map_smul,map_smul,hu,hv,smul_eq_mul,smul_eq_mul,mul_one,mul_one,
      Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

include C hs in
theorem source_exists : (source r A).Nonempty :=
  letI := C.ne
  hs.base_nonempty.image _

end Return

end PMix.Fixed
