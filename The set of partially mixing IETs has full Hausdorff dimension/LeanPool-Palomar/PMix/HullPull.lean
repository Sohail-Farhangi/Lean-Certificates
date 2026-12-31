module

public import PMix.HullEnergy

/-! # Twisted translation preserves the energy of every average -/
@[expose] public section
noncomputable section
namespace PMix.Twist
open MeasureTheory Filter Set PMix.Components PMix.Sectors
open scoped Topology
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {m : Measure X} {ν : Measure (X × X)} {T : Motion X}


namespace Hull

variable {I : Type*} {S : I → X → X} {W : I → X → ℂ} {u f g : X → ℂ}


variable {n : ℕ}

theorem Near.prev (h : Near m S W u (n+1) f) : Near m S W u n f := by
  refine ⟨h.avg,h.low.trans ?_⟩
  unfold toll
  rw [pow_succ _ n]
  nlinarith [sq_nonneg ((1 / 2 : ℝ)^n)]

theorem Near.pull (a : Admissible m S W u) (h : Near m S W u n f) (i : I) :
    Near m S W u n (act S W i f) := by
  refine ⟨h.avg.pull i,?_⟩
  have he : energy m (act S W i f) = energy m f := by
    have hs : Measurable (fun x ↦ ‖f x‖^2) := (h.avg.meas a).norm.pow_const _
    have ht := integral_map (μ:=m) (a.mp i).measurable.aemeasurable hs.aestronglyMeasurable
    rw [(a.mp i).map_eq] at ht
    unfold energy
    simp only [act,norm_mul,(a.phase i).2,one_mul]
    exact ht.symm
  rw [he]
  exact h.low

end Hull
end PMix.Twist
