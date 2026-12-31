module

public import PCoeff.WakePropagate

/-! # A uniform error estimate independent of the number of turns -/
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


namespace Wake
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}




def charge (J D : ℕ) : ℝ := 1+J*(8*D)

variable {J D n₁ : ℕ}

theorem active (Z : Floor W p x z d P) (hd : 0 < d) {T : ℝ} (hT : 0 < T)
    (hc : Calibrated Z hm T)
    (hx : Independent x) (hf : Grid f) (hf' : x ⬝ᵥ f = s) (hl : f l ≠ 0)
    (hg : |p.jump x l| ≤ x l) (hs : |s| ≤ x l)
    (hr : Fit k J D n₁ (x l) (p.jump x l) (height p z l) |s| t τ) :
    error W (n₁*p.jump x l) (n₁*height p z l) ≤ charge J D * error W s t := by
  let E := sweep W |s| t τ (n₁*p.jump x l) J D
  have he : MeasurableSet E := measurable_sweep ..
  have ht : 0 ≤ t := le_trans (mul_nonneg (by norm_num) hr.positive.le) hr.period
  have hm' := Defect.measurable W (n₁*p.jump x l) (n₁*height p z l)
  refine le_trans (b:=μ.real (miss W s t ∪ E)) ?_ ((measureReal_union_le _ _).trans ?_)
  · apply le_of_mul_le_mul_left _ hT
    rw [error,← (W.ver (2*t)).measureReal_preimage hm'.nullMeasurableSet,
      hc _ (hm'.preimage (W.ver _).measurable),hc _ ((Defect.measurable ..).union he)]
    apply Finset.sum_le_sum
    intro i _
    apply measureReal_mono _ (measure_ne_top_of_subset inter_subset_left
      (Defect.cell Z hm i).finite_pane)
    rintro ⟨u,y⟩ ⟨⟨hu,hy⟩,h⟩
    refine ⟨⟨hu,hy⟩,?_⟩
    by_cases ha : W.H.move s (P (L p x i+u) y) = W.V.move t (P (L p x i+u) y)
    · right
      by_contra hh
      exact propagate Z hr (required Z hd hx hf hf' hl hg hs ht (i:=i) hu hy ha) hh h
    exact Or.inl ha
  refine (add_le_add (le_refl (error W s t)) (cost W s t τ (n₁*p.jump x l) J D)).trans_eq ?_
  unfold charge
  ring

end Wake
end Riding
end Defect
end PMix.Fixed
