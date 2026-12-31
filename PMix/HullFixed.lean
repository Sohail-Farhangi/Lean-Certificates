module

public import PMix.HullPoint

/-! # The pointwise limit is invariant for every twisted generator -/
@[expose] public section
noncomputable section
namespace PMix.Twist
open MeasureTheory Filter Set PMix.Components PMix.Sectors
open scoped Topology
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {m : Measure X} {ν : Measure (X × X)} {T : Motion X}


namespace Hull

variable {I : Type*} {S : I → X → X} {W : I → X → ℂ} {u f g : X → ℂ}


variable [IsProbabilityMeasure m] {F : ℕ → X → ℂ}

theorem point_fixed (a : Admissible m S W u) (h : ∀ n, Near m S W u n (F n))
    (i : I) : act S W i (point F) =ᵐ[m] point F := by
  have hl := limit_point a h
  have hs := summable_gap a (F:=fun n ↦ act S W i (F n)) (G:=F)
    (fun n ↦ (h n).pull a i) h
  filter_upwards [hl,(a.mp i).quasiMeasurePreserving.ae hl,hs] with x hx hy hz
  have ht := ((hy.const_mul (W i x)).sub hx).norm
  exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique ht hz.tendsto_atTop_zero))

theorem projection (a : Admissible m S W u) :
    ∃ F : ℕ → X → ℂ, (∀ n, Blend S W u (F n)) ∧ Measurable (point F) ∧
      (∀ᵐ x ∂m, Tendsto (fun n ↦ F n x) atTop (𝓝 (point F x))) ∧
      ∀ i, act S W i (point F) =ᵐ[m] point F := by
  choose F h using approx m S W u
  exact ⟨F,fun n ↦ (h n).avg,mpoint (fun n ↦ (h n).avg.meas a),
    limit_point a h,point_fixed a h⟩

end Hull
end PMix.Twist
