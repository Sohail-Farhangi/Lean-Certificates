module

public import PCoeff.FlowSeparator
public import PCoeff.TraverseReturn
public import PCoeff.SplitDepth

/-! # Time bound without any genericity hypothesis -/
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


open PMix.Fixed.Clock Edge

theorem by_miss (C : Channeled π) {H : Block C.row C.L C.R 1}
    (hu : 0 ≤ u) (hl : u < C.eps) (hg : Gently C (Speed.length C.L*u))
    (hx : x ∈ slice C.R) (hf : Short H f)
    (he : Traverse.missed C.row (widthMap H x) f ≤ u) {U : List (Fin k)}
    (hw : height C.row (vector U - f) = 0) :
    (U.length:ℝ) ≤ Speed.length C.L * (Room.rate k C.eps * (2*(Speed.length C.L*u)) *
      Speed.length (spell H)) := by
  have : NeZero k := C.cut.ne
  obtain ⟨y,hy,hs⟩ := separator C.cut C.standard
  have hx' := (width_apply C.cut H hx).1
  have hh := above_of_missed C.cut C.standard hx' hy hu (C.zone.1 _ hx').1
    (he.trans_lt hl) he
  have ht := duration_bound C hg hx hy hs (H:=H) ⟨hf,hh⟩
  have hb := source_base C.cut C.standard hy
  have hd := total_bound (C.cut.loop H) C.standard.1 hb.1
  rw [hb.2,mul_one] at hd
  have hm := cost_floor (source_floor C.cut C.standard hy) U
  rw [Edge.cost,roof_eq C.standard.1 hw] at hm
  rw [← inv_mul_le_iff₀ (Speed.length_pos C.L)]
  exact (hm.trans ht).trans (mul_le_mul_of_nonneg_left hd
    (mul_nonneg (Room.rate_pos _ C.small).le (mul_nonneg zero_le_two hg.1)))

end Spot
end Peak.Channeled
end PMix.Fixed
