module

public import PCoeff.Representatives

/-! # Splicing a future and closing a reversed prefix -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

open Real Pressure
open scoped Classical
variable {ι α : Type} {G : Gauge α} {p : ℝ}

namespace Charts
open Site
variable (A : Charts G d) {D : ι → Site α} {l m : List ι} {n : ℕ}


variable [DecidableEq ι] [Fintype ι]

omit [Fintype ι] in
theorem prefix_kept (l : List ι) (x y : Choices D) :
    run D (Independent.retain l.toFinset x y) l = run D x l := by
  rw [run_eq]
  intro i hi
  simp [Independent.retain,hi]

omit [Fintype ι] in
theorem suffix_kept (h : (l++m).Nodup) (x y : Choices D) :
    run D (Independent.retain l.toFinset x y) m = run D y m := by
  rw [run_eq]
  intro i hi
  have hn : i ∉ l := fun hh ↦ (List.nodup_append.mp h).2.2 i hh i hi rfl
  simp [Independent.retain,hn]

theorem cut_eq (l : List ι) (x y : Choices D) :
    (cut D l).put x = (cut D l).put y ↔ run D x l = run D y l := by
  change Independent.retain l.toFinset x = Independent.retain l.toFinset y ↔ _
  simp [Independent.agree_retain,run_eq,Independent.agree]

theorem splice (h : (l++m).Nodup) (x y : Choices D) :
    A.width (l++m) ((cut D l).put x y) =
      A.forward (run D x l) (A.width m y) := by
  change A.width (l++m) (Independent.retain l.toFinset x y) = _
  rw [width_add,prefix_kept,width,suffix_kept h]
  rfl

end Charts

end Radial

end PMix.Fixed
