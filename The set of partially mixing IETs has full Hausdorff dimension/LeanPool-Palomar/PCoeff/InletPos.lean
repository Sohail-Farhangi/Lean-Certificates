module

public import PCoeff.StrictBranch

/-! # The interior suspension patch has positive ray mass -/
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

open Tape
variable {ξ ζ : Tape.Path (Gaps r A J)} {s t : ℤ}

open Sector
variable {U V : Set (Space k)}


include C hs

theorem inlet_bulk :
    (Matrix.toLin' (product ℝ A)) ⁻¹' bulk r ⊆
      Sector.cut (total r) (inlet r A) (Speed.length A) := by
  intro x hx
  let y := product ℝ A *ᵥ x
  have hy : y ∈ bulk r := hx
  have hc : y ∈ Suspend.cone r := interior_subset hy.1
  have ht : 0 < total r y := hy.2.1
  have he : undo A y = x := cancel' C.left x
  have hh := total_mono C.left hs.1 hc
  have hu := total_bound C.left hs.1 hc
  rw [he] at hh hu
  have : NeZero k := C.ne
  refine ⟨⟨_,strict_unit hy.1 ht,?_⟩,ht.trans_le hh,
    hu.trans (mul_le_of_le_one_right (Speed.length_pos _).le hy.2.2.le)⟩
  change unitVec r (undo A ((total r y)⁻¹ • y)) = unitVec r x
  rw [map_smul,he,unit_scale _ (inv_ne_zero ht.ne')]

theorem inlet_pos : 0 < rays (total r) (inlet r A) Set.univ := by
  have : NeZero k := C.ne
  have h := measure_mono (μ:=volume) (inlet_bulk C hs)
  rw [(volume_matrix C.left).measure_preimage (bulk_open r).measurableSet.nullMeasurableSet,
    cut_volume _ _ (Speed.length_pos A)] at h
  rw [rays_univ]
  by_contra! hf
  rw [nonpos_iff_eq_zero.mp hf,mul_zero] at h
  exact ((bulk_open r).measure_pos volume hs.bulk_nonempty).not_ge h

end Return

end PMix.Fixed
