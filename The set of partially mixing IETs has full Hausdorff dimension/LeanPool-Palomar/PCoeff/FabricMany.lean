module

public import PCoeff.FabricPeriod

/-! # Infinitely many points in the component of each interior point -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Fabric
open PMix.Rauzy PMix.Sectors PMix.Zip Suspend
variable {k : ℕ} {p : Rows (Fin k)} {i j : Fin k} {x z : Fin k → ℝ}
  {d g t u y : ℝ} {A : List (Fin k)}

namespace Sheet
variable (B : Sheet k)

open PMix.Sectors.Motion Defect
variable {s v : ℝ}

variable (hn : ¬Order.Flat B.row) (hs : Edge.Separated B.row (height B.row B.z))
  (hd : Order.Distinct B.row B.b B.w B.d)
include hn hs hd


theorem many_inside (hx : u ∈ Ioo 0 (B.w i)) (hy : y ∈ Ioo 0 (B.r i)) :
    (B.componentAt (B.put (B.L i+u) y)).Infinite := by
  let ε := min (min u (B.w i - u)) (min y (B.r i - y))
  have he : 0 < ε := lt_min (lt_min hx.1 (sub_pos.mpr hx.2)) (lt_min hy.1 (sub_pos.mpr hy.2))
  obtain ⟨v,hv⟩ := B.independent_periods hn hs
  refine (B.planeGrid hs hd).infinite (show 2 < 3 by decide) _ (plane B.field)
    (fun i ↦ B.period (v i)) (fun i ↦ B.period_mem hs hd _ _) hv B.ht he ?_
  intro w hw
  change ‖((w.1:ℝ),(w.2:ℝ))‖ < ε at hw
  simp only [Prod.norm_def,Real.norm_eq_abs,max_lt_iff,ε,lt_min_iff] at hw
  have hx' : u + (w.1:ℝ) ∈ Ico 0 (B.w i) :=
    ⟨by linarith [(abs_lt.mp hw.1.1.1).1],by linarith [(abs_lt.mp hw.1.2.1).2]⟩
  have hy' : y + (w.2:ℝ) ∈ Ico 0 (B.r i) :=
    ⟨by linarith [(abs_lt.mp hw.2.1.2).1],by linarith [(abs_lt.mp hw.2.2.2).2]⟩
  have h1 : u ∈ Ico 0 (B.w i) := Ioo_subset_Ico_self hx
  have h2 : y ∈ Ico 0 (B.r i) := Ioo_subset_Ico_self hy
  change B.ht (B.V.move w.2.val (B.H.move w.1.val (B.put (B.L i+u) y))) -
    B.ht (B.put (B.L i+u) y) = w.2.val
  rw [B.along h1 hx' h2,B.up,B.coords hx' hy',B.coords h1 h2]
  exact add_sub_cancel_left _ _

end Sheet

end Fabric

end PMix.Fixed
