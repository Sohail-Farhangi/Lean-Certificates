module

public import PCoeff.TwinFamily
public import PCoeff.TwinBound

/-! # A positive open box of suspension data at any accessible row -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Dock
open PMix.Rauzy Return PMix.Marker Suspend Radial Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {A J l v t b : List (Arrow (Fin k))} {x y z : Space k}
  {g : Gaps r A J} {F G : Set (Space k × Space k)}

open Sector
variable {a : Space k × Space k} {P : Space k × Space k → ℝ}

open PMix.Fixed.Clock Traverse.Twins
variable {u d b' : ℝ} {i j o : Fin k}


def middle (p : Rows (Fin k)) (d : ℝ) :=
  {z ∈ interior (Suspend.cone p) | total p z ∈ Ioo 0 (1/2) ∧
    ∀ i, d * total p z < height p z i}

theorem middle_open (p : Rows (Fin k)) (d : ℝ) : IsOpen (middle p d) := by
  have hh : IsOpen {z : Space k | ∀ i, d * total p z < height p z i} := by
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt
      (continuous_const.mul (total p).continuous_of_finiteDimensional)
      ((continuous_apply i).comp (row p).continuous_of_finiteDimensional)
  exact isOpen_interior.inter
    ((isOpen_Ioo.preimage (total p).continuous_of_finiteDimensional).inter hh)

theorem middle_pos (C : Return.Cut r A J) (hs : Standard r) (hp : Reach r p) :
    ∃ d, 0 < d ∧ 0 < volume (middle p d) := by
  let _ := C.ne
  obtain ⟨l,h⟩ := hp
  obtain ⟨x,hx⟩ := hs.bulk_nonempty
  let z := Suspend.act r A (unitVec r x)
  have hz : z ∈ inlet r A := ⟨_,strict_unit hx.1 hx.2.1,rfl⟩
  have ho : z ∈ strictBase r := (strict_branch hs.1 C.left).into (strict_unit hx.1 hx.2.1)
  let y := undo l z
  have hy := undo_inside h hs.1 ho.1
  have ht : 0 < total p y :=
    zero_lt_one.trans_le (ho.2.ge.trans (total_mono h hs.1 (interior_subset ho.1)))
  have hf := fee_pos C
  let c := (1/4)/total p y
  let d := (Speed.length A)⁻¹ / (2*total p y)
  have hc : 0 < c := by unfold c; positivity
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d,hd,(middle_open p d).measure_pos volume ⟨c • y,inside_smul hy hc,?_,?_⟩⟩
  · rw [map_smul,smul_eq_mul,show c = (1/4)/total p y from rfl,div_mul_cancel₀ _ ht.ne']
    norm_num
  intro i
  have hh : (Speed.length A)⁻¹ ≤ height p y i :=
    (source_floor C hs (inlet_source hz) i).trans
      (height_mono h hs.1 (interior_subset ho.1) i)
  change d * total p _ < row p _ _
  rw [map_smul,map_smul,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm d,
    mul_lt_mul_iff_right₀ hc]
  refine lt_of_lt_of_le ?_ hh
  unfold d
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  linarith only [mul_pos hf ht]

end Dock
end PMix.Fixed
