module

public import PCoeff.DefectTransport
public import PCoeff.BeamSame

/-! # Either outcome of any comparison is a diagnostic set -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Defect
open PMix.Sectors
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X]
  {μ : Measure X} [IsFiniteMeasure μ] {s t x y K u : ℝ} {E F G : Set X}

variable {W : Axes μ} {d M a b η : ℝ}

variable {R L : ℝ}


namespace Sentry
variable {p : X} {g h : ℝ}


omit [IsFiniteMeasure μ] [MeasurableEq X] in
theorem lift (hc : p ∉ clash W g t) :
    W.V.move t p ∈ miss W g h ↔ p ∈ miss W g h := by
  have hh : W.V.move t (W.H.move g p) = W.H.move g (W.V.move t p) := not_not.mp hc
  have he : W.V.move h (W.V.move t p) = W.V.move t (W.V.move h p) := by
    rw [← W.V.add,add_comm,W.V.add]
  simp only [miss,mem_ofPred_eq,← hh,he,Ne,(W.V.move t).injective.eq_iff]

theorem compare (W : Axes μ) (g h : ℝ) : Mark W (miss W g h) 2 where
  m := measurable W g h
  pos := zero_le_two
  exits s t := by
    refine le_trans (measureReal_mono ?_) (control W g t s)
    rintro p ⟨hp,h₀⟩
    exact not_not.mp fun hv ↦ h₀ ((lift hv).mpr hp)

theorem coincide (W : Axes μ) (g h : ℝ) : Mark W (miss W g h)ᶜ 2 where
  m := (measurable W g h).compl
  pos := zero_le_two
  exits s t := by
    refine le_trans (measureReal_mono ?_) (control W g t s)
    rintro p ⟨hp,h₀⟩
    exact not_not.mp fun hv ↦ h₀ (fun hh ↦ hp ((lift hv).mp hh))

end Sentry
end Defect
end PMix.Fixed
