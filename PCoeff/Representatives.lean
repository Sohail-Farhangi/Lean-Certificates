module

public import PCoeff.Charts
public import PCoeff.SegmentBall

/-! # Forward and reverse finite representatives -/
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


def width (l : List ι) (x : Choices D) := A.forward (run D x l) A.x₀
def column (l : List ι) (x : Choices D) := A.reverse (run D x l) A.y₀

theorem width_mem (l : List ι) (x : Choices D) : A.width l x ∈ A.X :=
  (A.f_range _ _ A.xmem).1
theorem column_mem (l : List ι) (x : Choices D) : A.column l x ∈ A.Y :=
  (A.r_range _ _ A.ymem).1

theorem width_add (l m : List ι) (x : Choices D) :
    A.width (l++m) x = A.forward (run D x l) (A.width m x) := by
  unfold width
  rw [run_append (fun w ↦ A.forward w A.x₀),A.f_add _ _ _ A.xmem]

theorem column_add (l m : List ι) (x : Choices D) :
    A.column (l++m) x = A.reverse (run D x m) (A.column l x) := by
  unfold column
  rw [run_append (fun w ↦ A.reverse w A.y₀),A.r_add _ _ _ A.ymem]

theorem width_follows (D : ι → Site α) (l : List ι) :
    follows A.F false D (A.width l) l := by
  intro a b he x
  change l = a ++ b at he
  rw [he,width_add]
  exact (A.f_range _ _ (A.width_mem _ _)).2

theorem column_follows (D : ι → Site α) (l : List ι) :
    follows A.R true D (A.column l) l := by
  intro a b he x
  change l = b ++ a at he
  rw [he,column_add]
  exact (A.r_range _ _ (A.column_mem _ _)).2

theorem width_slice (D : ι → Site α) (l : List ι) :
    Slice (A.width (D:=D) l) A.H A.U :=
  ⟨A.f_slice.hn,A.f_slice.un,fun i ↦ A.f_slice.bounded ⟨_,A.width_mem l i⟩,fun i j ↦
    A.f_slice.across ⟨_,A.width_mem l i⟩ ⟨_,A.width_mem l j⟩⟩

theorem column_slice (D : ι → Site α) (l : List ι) :
    Slice (A.column (D:=D) l) A.H A.U :=
  ⟨A.r_slice.hn,A.r_slice.un,fun i ↦ A.r_slice.bounded ⟨_,A.column_mem l i⟩,fun i j ↦
    A.r_slice.across ⟨_,A.column_mem l i⟩ ⟨_,A.column_mem l j⟩⟩

end Charts

end Radial

end PMix.Fixed
