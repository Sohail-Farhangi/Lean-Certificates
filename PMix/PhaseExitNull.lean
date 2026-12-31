module

public import PMix.PhaseNear
public import PMix.Graph

/-! # Weak limits of the recorded spectral laws have nonatomic exit vectors -/
@[expose] public section
noncomputable section
namespace PMix.Twist
open MeasureTheory Filter Set PMix.Components PMix.Sectors
open scoped Topology
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {m : Measure X} {ν : Measure (X × X)} {T : Motion X}

open Tower Period
open scoped ComplexConjugate Classical Matrix
variable {d : ℕ}


open PMix.Wedge PMix.Cascade PMix.Window
variable {H : ℕ → Row d} {τ : ℝ} {N : ℕ} {α : Fin d → ℂ}


def ExitNull (ρ : Measure (Book d)) :=
  ∀ α : Fin d → ℂ, ρ {z | exits z = α} = 0

variable {M : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure (Book d)} {b : ℕ → ℕ}

theorem exit_null (hd : Diffuse M H) (hb : Tendsto b atTop atTop)
    (ht : Tendsto (fun j ↦ M.map (record (H (b j)))) atTop (𝓝 ρ)) :
    ExitNull (ρ : Measure (Book d)) := by
  intro α
  let E := {z : Book d | exits z = α}
  let m : Measure (Book d) := ρ
  by_contra hn
  have he : 0 < m.real E := ENNReal.toReal_pos hn (measure_ne_top _ _)
  let a := m.real E/2
  have ha : 0 < a := half_pos he
  obtain ⟨τ,hτ,h⟩ := hd (a*a) (mul_pos ha ha)
  let V := nearExits α τ
  have hu : E ⊆ V := by
    intro z hz i
    rw [show exits z = α from hz,dist_self]
    exact half_pos hτ
  have hl : a < m.real V := (half_lt_self he).trans_le (measureReal_mono hu (measure_ne_top _ _))
  have hlt := (ENNReal.ofReal_lt_iff_lt_toReal ha.le (measure_ne_top m V)).mpr hl
  have hV : IsOpen V := near_open _ _
  have hi := ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht hV
  obtain ⟨j,hj,hj'⟩ := ((eventually_lt_of_lt_liminf (hlt.trans_le hi)).and
    (hb.eventually h)).exists
  let F := record (H (b j)) ⁻¹' V
  have hf : a < (M : Measure ℝ).real F := by
    change ENNReal.ofReal a < (M : Measure ℝ).map (record (H (b j))) V at hj
    rw [Measure.map_apply (record_continuous _).measurable hV.measurableSet] at hj
    exact (ENNReal.ofReal_lt_iff_lt_toReal ha.le (measure_ne_top _ _)).mp hj
  apply hj'.not_ge
  refine le_trans ?_ (measureReal_mono (near_close (H:=H) (N:=b j) (α:=α) hτ)
    (measure_ne_top _ _))
  rw [measureReal_prod_prod]
  exact mul_self_le_mul_self ha.le hf.le

end PMix.Twist
