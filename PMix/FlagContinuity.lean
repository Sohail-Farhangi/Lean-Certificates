module

public import PMix.FlagMap
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! # Continuity and integrability of flag observables -/
@[expose] public section
noncomputable section
open Matrix MeasureTheory
open scoped Matrix
namespace PMix.Wedge

variable {k : ℕ} {δ : ℝ} {M : Square k}

def first (z : Flag k δ) : Row k := z.1.1
def transverseRow (z : Flag k δ) : Row k := z.1.2

theorem first_cont (k : ℕ) (δ : ℝ) : Continuous (first (k := k) (δ := δ)) :=
  continuous_fst.comp continuous_subtype_val

theorem transverse_cont (k : ℕ) (δ : ℝ) :
    Continuous (transverseRow (k := k) (δ := δ)) :=
  continuous_snd.comp continuous_subtype_val

theorem row_cont (M : Square k) : Continuous (fun x : Row k ↦ x ᵥ* M) := by
  unfold Matrix.vecMul dotProduct
  fun_prop

def increment (M : Square k) (z : Flag k δ) :=
  Real.log (flux M (first z) (transverseRow z))

theorem flux_cont (h : Admissible δ M) :
    Continuous (fun z : Flag k δ ↦ flux M (first z) (transverseRow z)) := by
  have hf := (row_cont M).comp (first_cont k δ)
  have ht := (row_cont M).comp (transverse_cont k δ)
  exact ((cross_cont k).comp (hf.prodMk ht)).norm.div
    ((total_cont k).comp hf) (fun z ↦ (z.2.1.total_image h).ne')

theorem increment_cont (h : Admissible δ M) :
    Continuous (increment (δ := δ) M) :=
  (flux_cont h).log fun z ↦ (z.2.1.flux_pos h).ne'

theorem advance_cont (h : Admissible δ M) :
    Continuous (advance h) := by
  have hf := (row_cont M).comp (first_cont k δ)
  have ht := (row_cont M).comp (transverse_cont k δ)
  have hc := (total_cont k).comp hf
  have he := (total_cont k).comp ht
  have hc' : ∀ z : Flag k δ, total (first z ᵥ* M) ≠ 0 := fun z ↦
    (z.2.1.total_image h).ne'
  have hl := (hc.inv₀ hc').smul hf
  have hv := (flux_cont h).inv₀ (fun z ↦ (z.2.1.flux_pos h).ne')
  exact (hl.prodMk (hv.smul (ht.sub ((he.div hc hc').smul hf)))).subtype_mk _

theorem increment_integrable (h : Admissible δ M) (μ : Measure (Flag k δ))
    [IsFiniteMeasure μ] : Integrable (increment M) μ :=
  (increment_cont h).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end PMix.Wedge
