module

public import PCoeff.WakeExtract
public import PCoeff.WakeFit

/-! # The sampling window need not be the original comparison time -/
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

theorem cost (W : Axes μ) (s t r τ b : ℝ) (J F : ℕ) :
    μ.real (sweep W |s| r τ b J F) ≤ J*(8*F*error W s t) := by
  unfold sweep
  refine (measureReal_iUnion_fintype_le _).trans ?_
  refine le_trans (b:=∑ _ : Fin J, 8*(F:ℝ)*error W s t) ?_ (by simp [nsmul_eq_mul])
  apply Finset.sum_le_sum
  intro j _
  have hm := Beam.measurable_lapse W |s| (j.val*τ) F
  rw [(W.ver _).measureReal_preimage (hm.union (hm.preimage (W.hor _).measurable)).nullMeasurableSet]
  refine (measureReal_union_le _ _).trans ?_
  rw [(W.hor _).measureReal_preimage hm.nullMeasurableSet]
  linarith only [Beam.rate W s (j.val*τ) t F]

theorem far (Z : Floor W p x z d P)
    (hr : Fit k J D n₁ (x l) (p.jump x l) (height p z l) |s| r τ)
    (t : ℝ) :
    error W (n₁*p.jump x l) (n₁*height p z l) ≤
      μ.real {q | Avoid W P p x z l r q} + J*(8*D*error W s t) := by
  have hm' := Defect.measurable W (n₁*p.jump x l) (n₁*height p z l)
  rw [error,← (W.ver (2*r)).measureReal_preimage hm'.nullMeasurableSet]
  refine le_trans ?_ ((measureReal_union_le _ _).trans
    (add_le_add le_rfl (Spray.cost W s t r τ (n₁*p.jump x l) J D)))
  refine measureReal_mono ?_
  intro q hq
  by_contra h
  have h' := not_or.mp h
  exact Wake.propagate Z hr h'.1 h'.2 hq

end Spray
end Riding
end Defect
end PMix.Fixed
