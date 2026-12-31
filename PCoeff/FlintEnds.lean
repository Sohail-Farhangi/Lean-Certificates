module

public import PCoeff.FlintOpen
public import PCoeff.FlintTime
public import PCoeff.FlintPrimitive
public import PCoeff.FlowDominant

/-! # The entrance admits a wide tower and the exit admits none -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed






variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}
namespace Peak.Channeled
open PMix.Rauzy Return Defect Suspend Fabric
open scoped Matrix
variable {C : Channeled π} {x z : Fin k → ℝ} {s t : ℝ}

namespace Spot
variable {X Y : Spot C} {H : Block C.row C.L C.R 1}


open PMix.SectionMap

variable {f : Fin k → ℝ}

open PMix.Fixed.Clock Edge Traverse Traverse.Bank


open Prism.Hinge Prism.Hinge.Strand


variable {q : Rows (Fin k)} {w i : Fin k} {l : List (Arrow (Fin k))} {y : Fin k → ℝ}

open RankBand.Harbor Traverse.Region
variable {M N : List (Arrow (Fin k))} {b : Fin k → ℝ} {a : ℝ} {j : Fin k}


open Flint
variable {D : ℝ}

theorem start_open (X : Spot C) (hd : 0 ≤ D)
    (h : missed C.row X.w f + D < (Speed.length C.L)⁻¹ * C.eps) :
    Opened D (missed C.row X.w f) X.w (height C.row X.z) := by
  let i := C.label.a
  have hz := source_base C.cut C.standard X.rear
  have ht := source_floor C.cut C.standard X.rear i
  have hx := (C.zone.1 _ X.front).1 i
  have hh := mul_le_mul ht hx C.small.le ((fee_pos C.cut).le.trans ht)
  have ha := mul_le_mul_of_nonneg_right ((height_le hz.1 i).trans_eq hz.2) hd
  exact ⟨i,by linarith only [h,hh,ha]⟩

theorem exit_closed (hx : x ∈ slice C.R) (hz : z ∈ source C.row C.L)
    (hf : Wins H u x z f) (hd : |C.row.jump (widthMap H x) ⬝ᵥ f| ≤ D) :
    ¬ Opened D (missed C.row (widthMap H x) f) ((den H x)⁻¹ • x)
      (height C.row z ᵥ* product ℝ (spell H)) := by
  have hh := C.cut.loop H
  have hc := source_base C.cut C.standard hz
  have ht (j) : 0 < height C.row (undo (spell H) z) j := (fee_pos C.cut).trans_le
    ((source_floor C.cut C.standard hz j).trans (height_mono hh C.standard.1 hc.1 j))
  rw [← undo_height hh C.standard.1]
  rintro ⟨i,hi⟩
  exact (hf.1 z hz i).not_ge (Flint.time hh C.standard.1 (unscaled C.cut hx H)
    (slice_normal C.cut (width_apply C.cut H hx).1) (fun j ↦ (height_le hc.1 j).trans_eq hc.2)
    ht hd hi)

end Spot
end Peak.Channeled
end PMix.Fixed
