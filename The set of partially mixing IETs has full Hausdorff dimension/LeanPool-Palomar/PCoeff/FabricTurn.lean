module

public import PCoeff.FabricCalibrate
public import PCoeff.DefectUpper
public import PCoeff.DefectLower

/-! # The commutator around a rectangle and its left seam -/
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


def turnAt (s t : ℝ) : Equiv.Perm B.Points :=
  (((B.H.move (-s)).trans (B.V.move (-t))).trans (B.H.move s)).trans (B.V.move t)

theorem turn_ne (s t : ℝ) (p : B.Points) :
    B.turnAt s t p ≠ p ↔ p ∈ clash B.axes (-s) (-t) := by
  have hh : B.V.move t (B.H.move s (B.H.move (-s) (B.V.move (-t) p))) = p := by
    rw [← B.H.add,neg_add_cancel,B.H.zero,← B.V.add,neg_add_cancel,B.V.zero]
  unfold turnAt
  simp only [Equiv.trans_apply,ne_eq]
  change _ ↔ ¬ B.V.move (-t) (B.H.move (-s) p) = B.H.move (-s) (B.V.move (-t) p)
  exact not_congr ⟨fun he ↦ (B.H.move s).injective ((B.V.move t).injective (he.trans hh.symm)),
    fun he ↦ (congrArg (B.V.move t) (congrArg (B.H.move s) he)).trans hh⟩

def knot (i : Fin k) (u v : ℝ) := B.put (B.L i+u) (B.high i+v)

theorem merge (hu : u ∈ Ico 0 B.d) (v : ℝ) : B.knot B.b u v = B.knot B.a u v := by
  have hh := B.over (i:=B.b) (x:=u) ⟨hu.1,hu.2.trans_le (B.room.wide _)⟩ v
  have hr : B.R B.b = 0 := by simp [R,b,PMix.Zip.R,B.m.axis.2.2.2,position]
  have hl : B.L B.a = 0 := by simp [L,a,PMix.Zip.L,B.m.axis.2.2.1,position]
  simpa only [knot,hl,B.high_zero,zero_add,hr,B.r_eq,B.low_zero,sub_zero] using hh

end Sheet

end Fabric

end PMix.Fixed
