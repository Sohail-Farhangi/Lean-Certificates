module

public import PCoeff.FabricScale
public import PCoeff.FabricWalk

/-! # A two-scale change of section along a labelled path -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Fabric
open PMix.Rauzy PMix.Sectors PMix.Zip Suspend
variable {k : ℕ} {p : Rows (Fin k)} {i j : Fin k} {x z : Fin k → ℝ}
  {d g t u y : ℝ} {A : List (Fin k)}

variable {X : Type*} {P : ℝ → ℝ → X} {H : Motion X} {c h : ℝ}
  {l : List (Arrow (Fin k))} {q : Rows (Fin k)} {w : Fin k → ℝ}

open scoped Matrix
variable {B T U : Sheet k}


structure Route (B T : Sheet k) (c h : ℝ) : Prop where
  pos : 0 < c
  high : 0 < h
  path : ∃ l, Walk B.row l T.row ∧ Widths l B.w (c • T.w) ∧
    B.z = product ℝ l *ᵥ (h • T.z)

namespace Route
variable (F : Route B T c h)
include F

theorem transported :
    ∃ u, 0 < u ∧ u ≤ T.d ∧
      PMix.Zip.Chart (scaled B.H c) (chartOn B.put c h) u T.row T.w T.z := by
  obtain ⟨l,hl,hw,he⟩ := F.path
  let u := min T.d (B.d / c)
  have hu : 0 < u := lt_min T.room.pos (div_pos B.room.pos F.pos)
  have h₁ : u ≤ T.d := min_le_left _ _
  have h₂ : c*u ≤ B.d := by
    rw [mul_comm]
    exact (le_div_iff₀ F.pos).mp (min_le_right _ _)
  have ht := narrow B.chart h₂
  rw [he] at ht
  exact ⟨u,hu,h₁,resize F.high F.pos (chart_walk ht hl B.valid hw fun i ↦
    mul_le_mul_of_nonneg_left (h₁.trans (T.room.wide i)) F.pos.le)⟩

theorem height_path : ∃ l, Walk B.row l T.row ∧ Widths l B.w (c • T.w) ∧
    h • T.r = B.r ᵥ* product ℝ l := by
  obtain ⟨l,hl,hw,he⟩ := F.path
  refine ⟨l,hl,hw,?_⟩
  have ht (B : Sheet k) : B.r = height B.row B.z := funext fun i ↦ (Defect.height_roof _ _ _).symm
  rw [ht,ht,he,← height_walk hl B.valid]
  exact (map_smul (Suspend.row T.row) h T.z).symm

end Route

end Fabric

end PMix.Fixed
