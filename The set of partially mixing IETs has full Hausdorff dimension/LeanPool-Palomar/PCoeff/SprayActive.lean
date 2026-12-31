module

public import PCoeff.SprayTardy

/-! # The defect budget for an arbitrary sampling horizon -/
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

open scoped Matrix
variable {f : Fin k → ℝ} {hm : Measurable (Function.uncurry P)}
  {Z : Floor W p x z d P} {q : X} {r : ℝ} {w : List (Fin k)}


variable {r₀ : Rows (Fin k)} {e₀ : Arrow (Fin k)} {A : Set X} {G F : Set ℝ}
  {a₀ b₀ z₀ : Fin k → ℝ} {j₀ i₀ : Fin k} {s₀ : ℝ}

namespace Riding

open Prism.Hinge.Strand PMix.Sectors
variable {H : Motion X} {B C : List (Fin k)} {o : Fin k}

open Prism.Hinge
variable {c : ℝ} {U V : List (Fin k)}

open Absolute.Frame PMix.Window
variable {n m₁ : Fin k}


namespace Spray
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}



open Wake Prism.Shape Traverse.Region Return
variable {J D n₁ : ℕ} {M₀ : List (Arrow (Fin k))}


def budget (R : ℝ) (J D : ℕ) := R + J*(8*(D:ℝ))

theorem active (Z : Floor W p x z d P) (hc : Calibrated Z hm K)
    (hK : 0 < K) (R : ℝ)
    (hr : Fit k J D n₁ (x l) (p.jump x l) (height p z l) |s| r τ)
    (hu : error W s t ≤ u) (hb : delay p x z l r ≤ K * (R*u)) :
    error W (n₁*p.jump x l) (n₁*height p z l) ≤ budget R J D * u := by
  let E := Wake.sweep W |s| r τ (n₁*p.jump x l) J D
  let B := W.V.move (2*r) ⁻¹' miss W (n₁*p.jump x l) (n₁*height p z l)
  have hm' := Defect.measurable W (n₁*p.jump x l) (n₁*height p z l)
  have ht : 0 ≤ r := (mul_nonneg (by norm_num) hr.positive.le).trans hr.period
  have hB : MeasurableSet B := hm'.preimage (W.ver _).measurable
  have hv : μ.real (B \ E) ≤ R*u := by
    refine le_of_mul_le_mul_left ((tardy Z hc ht (hB.diff (measurable_sweep ..))
      (l:=l) ?_).trans hb) hK
    intro q hq
    by_contra h
    exact Wake.propagate Z hr h hq.2 hq.1
  rw [error,← (W.ver (2*r)).measureReal_preimage hm'.nullMeasurableSet]
  have hi : B ⊆ (B \ E) ∪ E := fun q h ↦ or_iff_not_imp_right.mpr (fun h' ↦ ⟨h,h'⟩)
  refine (measureReal_mono hi).trans ((measureReal_union_le ..).trans
    ((add_le_add hv (Spray.cost W s t r τ (n₁*p.jump x l) J D)).trans ?_))
  unfold budget
  linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ (J:ℝ)*(8*D) by positivity)]

end Spray
end Riding
end Defect
end PMix.Fixed
