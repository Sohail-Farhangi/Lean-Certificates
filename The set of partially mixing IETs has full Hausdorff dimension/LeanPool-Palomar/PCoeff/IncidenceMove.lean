module

public import PCoeff.IncidenceFrost
public import PCoeff.GridBalls

/-! # Packing translates of a slab -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Incidence
open Metric Radial
open scoped Classical
variable {k : ℕ} {x y z v w : Space k} {f g : Space k →L[ℝ] ℝ}
  {a b c d r s t u C D K L M R S U V ε : ℝ}
  {μ ν : Measure (Space k)} {E F X Y : Set (Space k)}


def band (f : Space k →L[ℝ] ℝ) (r : ℝ) := {x | |f x| ≤ r}

theorem meas_band (f : Space k →L[ℝ] ℝ) (r : ℝ) : MeasurableSet (band f r) :=
  measurableSet_le f.continuous.abs.measurable measurable_const

def move (E : Set (Space k)) (v : Space k) (r : ℝ) (n : ℕ) :=
  (fun x ↦ x + ((n:ℝ)*(3*r)) • v) ⁻¹' E

theorem move_away (hr : 0 < r) (he : E ⊆ band f r) (hv : f v = 1)
    {m n : ℕ} (h : m < n) : Disjoint (move E v r m) (move E v r n) := by
  apply Set.disjoint_left.mpr
  intro x hm hn
  have h₁ : |f (x + ((m:ℝ)*(3*r)) • v)| ≤ r := he hm
  have h₂ : |f (x + ((n:ℝ)*(3*r)) • v)| ≤ r := he hn
  simp only [map_add,map_smul,smul_eq_mul,hv,mul_one,abs_le] at h₁ h₂
  have hi : (m:ℝ) + 1 ≤ n := by exact_mod_cast h
  linarith only [h₁.1,h₂.2,mul_le_mul_of_nonneg_right hi hr.le,hr]

theorem move_union (hr : 0 < r) (he : E ⊆ band f r) (hv : f v = 1)
    (hm : MeasurableSet E) (hE : volume E ≠ ∞) (m : ℕ) :
    volume.real (⋃ i : Fin m, move E v r i) = m * volume.real E := by
  have hd : Pairwise (Function.onFun Disjoint (fun i : Fin m ↦ move E v r i)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h|h
    · exact move_away hr he hv h
    exact (move_away hr he hv h).symm
  rw [measureReal_iUnion_fintype hd
    (fun _ ↦ hm.preimage (measurable_id.add_const _))
    (fun _ ↦ by rw [move,measure_preimage_add_right]; exact hE)]
  simp [move,measureReal_def,measure_preimage_add_right]

end Incidence

end PMix.Fixed
