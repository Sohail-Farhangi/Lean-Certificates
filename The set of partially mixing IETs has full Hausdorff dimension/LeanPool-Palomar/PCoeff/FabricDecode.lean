module

public import PCoeff.FabricCalibrate
public import PMix.ZipRealizes

/-! # Recoding a suspension point in any chart -/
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

variable {X : Type*} {P : ℝ → ℝ → X} {H : Motion X}


def decode (P : ℝ → ℝ → X) (q : B.Points) := P (B.read q).1 (B.read q).2

variable (E : PMix.Zip.Chart H P d B.row B.w B.z)
include E

theorem draw_base (x : Strip B.w) (t : ℝ) :
    B.decode P (B.put (B.top x).val t) = P (B.top x).val t := by
  let G (p : Strip B.w × ℝ) := P (B.top p.1).val p.2
  have hg (p : Strip B.w × ℝ) : G (B.upMap.deck p) = G p := by
    change P (B.top (B.upMap.base p.1)).val (p.2 - B.r p.1.val.1) = P (B.top p.1).val p.2
    rw [B.enter,B.bottom_eq,B.top_eq,← E.over _ _ p.1.property,add_sub_cancel]
  rw [B.put_top,RoofMap.Drawing.put,RoofMap.realize_coord]
  exact RoofMap.realizes (R := B.upMap) hg (x,t)

theorem draw_put {x : ℝ} (hx : x ∈ Ico 0 B.W) (t : ℝ) :
    B.decode P (B.put x t) = P x t := by
  have hv := B.draw_base E (B.top.symm ⟨x,hx⟩) t
  rw [Equiv.apply_symm_apply] at hv
  exact hv


end Sheet

end Fabric

end PMix.Fixed
