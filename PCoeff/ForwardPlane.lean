module

public import PCoeff.TileBalls
public import PCoeff.Plane

/-! # The forward plane for the dimension estimate -/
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


theorem tileDiam (H : C.br.UniformRows returnMatrix c δ) (w : Block r A J n)
    (x : Space k) (hx : x ∈ tile w) (y : Space k) (hy : y ∈ tile w) :
    ‖x-y‖ ≤ (δ⁻¹*δ⁻¹)*exp (-(-log (1-c)) * n) := by
  rw [C.tile_eq] at hx hy
  have ht := (Metric.edist_le_ediam_of_mem hx hy).trans (H.diam _)
  rw [edist_dist,dist_eq_norm,List.length_ofFn] at ht
  have hp := H.floor
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ht

def planeAux (H : C.br.UniformRows returnMatrix c δ) :
    Plane (gauge C M) k where
  tile := tile
  D := δ⁻¹*δ⁻¹
  a := -log (1-c)
  Z := C.cost
  bound := mul_self_nonneg _
  positive := neg_pos.mpr (log_neg (sub_pos.mpr H.lt) (sub_lt_self _ H.pos))
  constant := C.cost_pos.le
  diameter := tileDiam C H
  volume := tileBall C M

def forwardPlane : Plane (gauge C M) k :=
  planeAux C M C.constants.choose_spec.choose_spec.2

theorem forwardTile (w : Block r A J n) :
    (forwardPlane C M).tile w = tile w := rfl

end Return

end PMix.Fixed
