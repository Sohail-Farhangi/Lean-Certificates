module

public import PCoeff.DefectMark
public import PCoeff.DefectSpread

/-! # Recenter a long comparison from a single diagnostic patch -/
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

variable {Z : Floor W p x z d P} {hm : Measurable (Function.uncurry P)}
  {T : ℝ} (h : Calibrated Z hm T)


variable {G : Set X} {ε C : ℝ}

theorem anchor_estimate (hc : Calibrated Z hm T) (h₀ : ∑ l, x l = 1)
    (h₁ : ∑ l, height p z l = 1) (hb : FlatBase W x P d) (hh : horizontal W)
    (hG : Mark W G C) (ha : Anchor x P d ε G) (he : 0 < ε)
    (hl : (4+ε*C) * error W s t < ε * μ.real G) :
    ∃ u v : ℝ, |u| ≤ ε ∧ |v| ≤ ε ∧ T * error W u (t-v) ≤ 3*ε := by
  have hi := hG.survive s t
  have hp := mul_le_mul_of_nonneg_left hi he.le
  obtain ⟨p,⟨h₁',h₂⟩,h₃⟩ := fault_pick hh
    (hG.m.inter (hG.m.preimage (W.ver t).measurable)) he
    (s:=s) (t:=t) (by linarith only [hp,hl])
  obtain ⟨a,b,u,v,ha',ha'',hb₀,hb₁,rfl,h₄,hu,hv⟩ := ha _ h₁' _ h₂
  have h₅ := hc.spread h₀ h₁ hb ha' ha'' hb₀ hb₁ (t:=t) h₄
  exact ⟨u,v,hu,hv,by linarith only [h₃,hu,h₅]⟩

end Defect

end PMix.Fixed
