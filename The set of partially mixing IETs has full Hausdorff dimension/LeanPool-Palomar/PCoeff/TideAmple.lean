module

public import PCoeff.TideBroad
public import PCoeff.HarborChart

/-! # A local comparison entering a two-column margin event -/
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


open PMix.Fixed.Clock Edge Traverse RankBand.Harbor
variable {a : ℝ} {p : Rows (Fin k)} {M : List (Arrow (Fin k))}

open RankBand RankBand.Tide Dock PMix.Marker Radial
variable {R : ℝ}


def charge (C : Channeled π) := toll C * Speed.length C.L

theorem charge_pos (C : Channeled π) : 0 < charge C := by
  have : NeZero k := C.cut.ne
  have h := Speed.length_pos C.L
  unfold charge toll
  positivity

def Ample (C : Channeled π) (R u : ℝ) :=
  {a : Space k × Space k | a.1 ∈ slice C.R ∧ a.2 ∈ source C.row C.L ∧
    ∃ f, Above C.row a.1 a.2 f (1-u) ∧ C.row.jump a.1 ⬝ᵥ f ≠ 0 ∧
    ∃ q, ∃ D : Port C.row C.L C.R q, a.1 ∈ raw (marked C.L C.R D.gap.val) ∧
    ∃ y, Widths D.start a.1 y ∧ MarginPairs y |C.row.jump a.1 ⬝ᵥ f| R}

theorem ample_cover (hf : Relay.Loft.Matched C.row) (hu : 0 ≤ u) :
    Ample C R u ≤ᵐ[pairedLaw C.row C.L C.R] Broad C.row C.L C.R R (charge C * u) := by
  have : NeZero k := C.cut.ne
  filter_upwards [law_independent C.cut] with a hi ha
  obtain ⟨hx,hz,f,h,hs,q,D,ht,y,hw,hm⟩ := ha
  have hn := (slice_normal C.cut hx).1
  have hb := source_base C.cut C.standard hz
  have h₀ (i) := (fee_pos C.cut).trans_le (source_floor C.cut C.standard hz i)
  have hg := (hf.budget C.standard hn hi h₀ hs f).1
  refine ⟨hb.1,q,D,ht,y,hw,f,_,1,fun i ↦ (height_le hb.1 i).trans_eq hb.2,
    zero_le_one,hm,hg,?_⟩
  have he := missed_upper C.cut C.standard C.bent C.swept hx hz hu h
  rw [missed_eq C.standard.1 hn rfl] at he
  have hl := (area_normal C.cut C.standard hx hz).1
  have hh := (inv_le_iff_one_le_mul₀ (Speed.length_pos C.L)).mp hl
  rw [one_mul]
  refine he.trans ?_
  unfold charge toll
  have h₁ := Speed.length_pos C.L
  have h₂ := mul_le_mul_of_nonneg_left hh
    (show 0 ≤ Speed.length C.L * (1+Speed.length C.L) * u by positivity)
  rw [mul_one] at h₂
  exact h₂.trans_eq (by ring)

end Spot
end Peak.Channeled
end PMix.Fixed
