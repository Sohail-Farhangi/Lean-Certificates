module

public import PCoeff.DefectSquare
public import PCoeff.DefectContained
public import PCoeff.DefectAnchor

/-! # Small comparison error implies a nearby return at a fixed aperture -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Defect
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X] {μ : Measure X} [IsFiniteMeasure μ]
  {W : Axes μ} {k : ℕ} {p : Rows (Fin k)} {x z : Fin k → ℝ} {i j : Fin k}
  {d K M s t a b u v y : ℝ} {P : ℝ → ℝ → X}

open PMix.Fixed.Order
variable {m : Marks p} {g e : ℝ}


variable {Z : Floor W p x z d P} {hm : Measurable (Function.uncurry P)}
  {T : ℝ}

namespace Room

theorem center (hc : Calibrated Z hm T) (h : Room m x z d g) (D : Apart m x d)
    (hf : Full p x z P) (hs : Separated p (height p z)) (hh : horizontal W)
    (h₀ : ∑ i, x i = 1) (h₁ : ∑ i, height p z i = 1)
    (hT : T ∈ Icc d 1) (hM : 0 ≤ M) (he : e ∈ Ioc 0 d)
    (he' : 18*M^3*(3*e) ≤ d)
    (hl : (4+e*10)*error W s t < e*(e*e)) : Nearby W d M t := by
  have ha := size hc h D hs he
  have hp : e*e ≤ μ.real (pulse W m x z g e) :=
    ha.trans (mul_le_of_le_one_left measureReal_nonneg hT.2)
  obtain ⟨u,v,hu,hv,he₁⟩ := anchor_estimate hc h₀ h₁ (h.flat Z) hh
    (mark_pulse W m x z g e) (h.anchor Z D hf he) he.1
    (hl.trans_le (mul_le_mul_of_nonneg_left hp he.1.le))
  refine ⟨u,v,hu.trans he.2,hv.trans he.2,?_⟩
  apply le_of_mul_le_mul_left _ (h.pos.trans_le hT.1)
  rw [mul_one,mul_comm T, mul_assoc,mul_comm (error _ _ _)]
  exact (mul_le_mul_of_nonneg_left he₁ (by positivity : 0 ≤ 18*M^3)).trans
    (he'.trans hT.1)

end Room

end Defect

end PMix.Fixed
