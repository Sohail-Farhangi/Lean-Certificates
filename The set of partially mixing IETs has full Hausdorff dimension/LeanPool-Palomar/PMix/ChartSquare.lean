module

public import PMix.ChartDispute

/-! # The original disagreement event on the unit square -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Reversal
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {h x : Row (n+2)} {σ δ : ℝ}

variable {w r : Row (n+2)} {p q : Plane} {l : List (Fin (n+2))}

theorem square_full : ∀ᵐ p ∂μ.prod μ, p ∈ squareUnit := by
  rw [← square_law]
  exact ae_restrict_mem square_meas

theorem toss_dispute (S : Set ℝ) (k : ℕ) :
    (μ.prod μ).real (dispute (toss x k) (Prod.fst ⁻¹' S)) =
      μ.real (Cuts.failAt (exchange (evenOrder n) x) (Motion.flag S) k) := by
  have he : dispute (toss x k) (Prod.fst ⁻¹' S) =
      Cuts.failAt (exchange (evenOrder n) x) (Motion.flag S) k ×ˢ (univ : Set ℝ) := by
    rw [Motion.fail_eq]
    ext p
    change (¬ (p.1 ∈ S ↔ (exchange (evenOrder n) x)^[k] p.1 ∈ S)) ↔ _
    simp only [mem_prod,mem_univ,and_true,mem_union,Set.mem_sdiff,mem_preimage]
    tauto
  rw [he,measureReal_def,Measure.prod_prod,measure_univ,mul_one]
  rfl

theorem msource (s : ℝ) : Measurable (source x s) :=
  (mflatten (x := x)).comp ((measurable_const.mul measurable_fst).prodMk
    (measurable_const.mul measurable_snd))

end PMix.Reversal
