module

public import PCoeff.FabricBasepoint
public import PCoeff.OrderIndependent

/-! # Independent periods in the action on components -/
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


def period (i : Fin k) : B.field × B.field :=
  (⟨B.L i - B.R i,B.field.sub_mem (B.kL i) (B.kR i)⟩,⟨B.r i,B.kr i⟩)

theorem period_mem (hs : Edge.Separated B.row (height B.row B.z))
    (hd : Order.Distinct B.row B.b B.w B.d) (q : B.Points) (i : Fin k) :
    B.period i ∈ (B.planeGrid hs hd).periods q := by
  obtain ⟨a,b,u,y,hu,hy,he⟩ := B.at_base q i
  have hw : u ∈ Ico 0 (B.w i) := ⟨hu.1,hu.2.trans_le (B.room.wide _)⟩
  have hh := B.room.flat B.floor (B.R i + u) (B.bottom ⟨(i,u),hw⟩).property
    (B.L i + u) (B.top ⟨(i,u),hw⟩).property y hy
  rw [add_sub_add_right_eq_sub] at hh
  apply (B.planeGrid hs hd).base b a
  change B.H.move (B.L i - B.R i) (B.V.move (B.r i)
    (B.H.move a.val (B.V.move b.val q))) = B.H.move a.val (B.V.move b.val q)
  rw [he,B.up,add_comm y,B.over hw]
  exact hh

theorem independent_periods (hn : ¬Order.Flat B.row)
    (hs : Edge.Separated B.row (height B.row B.z)) :
    ∃ v : Fin 3 → Fin k, Function.Injective (fun c : Fin 3 → ℤ ↦
      (plane B.field (∑ i, c i • B.period (v i))).2) := by
  obtain ⟨v,hv⟩ := B.m.axis.independent hn B.pos hs
  refine ⟨v,fun c d h ↦ hv ?_⟩
  simp only [map_sum,map_zsmul,Prod.snd_sum,Prod.smul_snd] at h
  simp only [height_roof]
  exact h

end Sheet

end Fabric

end PMix.Fixed
