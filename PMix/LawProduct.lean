module

public import PMix.LawSections

/-! # From rectangular balance to a product law -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter PMix.Cascade
open scoped Classical
namespace PMix.Reversal.Chain

variable {n : ℕ} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



variable {l : ℕ}


open scoped InnerProductSpace Topology
variable {E B : Set ℝ} {s r b : ℕ} {K : Fin (n+2)}

open PMix.Variation
variable {R : Measure Plane} [IsFiniteMeasure R]


theorem factorization (hf : R.map Prod.fst ≪ μ) (hs : R.map Prod.snd ≪ μ)
    (hb : P.RectBalance R) : R = (R.map Prod.fst).prod μ := by
  symm
  apply Measure.prod_eq
  intro E B he hm
  let ν := (R.restrict (Prod.snd ⁻¹' B)).map Prod.fst
  have hr : ν ≪ μ := (Measure.absolutelyContinuous_of_le
    (Measure.map_mono Measure.restrict_le_self measurable_fst)).trans hf
  have hv (G : Set ℝ) (hg : MeasurableSet G) : ν G = R (G ×ˢ B) := by
    unfold ν
    rw [Measure.map_apply measurable_fst hg,Measure.restrict_apply (hg.preimage measurable_fst)]
    rfl
  have : IsFiniteMeasure (μ B • R.map Prod.fst) :=
    Measure.smul_finite _ (measure_ne_top _ _)
  have hc : ν = μ B • R.map Prod.fst := by
    apply P.ext_levels hr (hf.smul_left (μ B))
    intro q I a _ ha
    rw [hv _ ((P.level q).floor_meas ha),Measure.smul_apply,smul_eq_mul,mul_comm]
    exact P.rect_on_levels hs hb ha hm
  rw [← hv E he,hc,Measure.smul_apply,smul_eq_mul,mul_comm]

end PMix.Reversal.Chain
