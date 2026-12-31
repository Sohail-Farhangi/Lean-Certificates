module

public import PCoeff.FabricFlags

/-! # Total horizontal and vertical displacement on the end columns -/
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


theorem finish {q : List (Fin k)} (hn : (q++[i]).Nodup)
    (hf : ∀ j, j ∈ q++[i]) (x : Fin k → ℝ) :
    position (q++[i]) x i + x i = ∑ j, x j := by
  rw [← spanLen_full hn hf,position_at _ _ (fun h ↦ hn.disjoint h List.mem_cons_self),
    spanLen_append]
  simp [spanLen]

theorem top_sum (x : Fin k → ℝ) :
    PMix.Zip.L B.row x B.b + x B.b = ∑ j, x j := by
  have hn := B.valid.1
  have hf (i) := (B.valid.2.2 i).1
  rw [B.m.axis.2.2.1] at hn
  rw [PMix.Zip.L,B.m.axis.2.2.1]
  exact finish (q:=B.a::B.m.A) hn (fun i ↦ by simpa [B.m.axis.2.2.1,a,b] using hf i) x
theorem bottom_sum (x : Fin k → ℝ) :
    PMix.Zip.R B.row x B.a + x B.a = ∑ j, x j := by
  have hn := B.valid.2.1
  have hf (i) := (B.valid.2.2 i).2
  rw [B.m.axis.2.2.2] at hn
  rw [PMix.Zip.R,B.m.axis.2.2.2]
  exact finish (q:=B.b::B.m.B) hn (fun i ↦ by simpa [B.m.axis.2.2.2,a,b] using hf i) x

end Sheet

end Fabric

end PMix.Fixed
