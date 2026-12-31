module

public import PMix.ProductErgodic
public import PMix.GraphScheme
public import Mathlib.Dynamics.Ergodic.Extreme
public import Mathlib.Dynamics.Ergodic.RadonNikodym

/-! # The product component of a limiting self-joining

Under positive partial mixing the square is ergodic. Thus the absolutely
continuous summand of every limiting graph is a constant times the product.
The constant is the complement of the total singular mass. To turn this into
a comparison it remains to realize that singular mass by near-returns, with
no requirement that they be along the original sequence.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace PMix

def singularMass (ρ : CouplingSpace) : ℝ :=
  ((ρ : Measure (ℝ × ℝ)).singularPart (μ.prod μ)).real univ

variable {T : ℝ → ℝ} {α : ℝ} {ρ : CouplingSpace}

theorem singularMass_set (ρ : CouplingSpace) :
    ∃ Z : Set (ℝ × ℝ), MeasurableSet Z ∧ (μ.prod μ) Z = 0 ∧
      (ρ : Measure (ℝ × ℝ)).real Z = singularMass ρ := by
  let ν := (ρ : Measure (ℝ × ℝ))
  obtain ⟨Z,hZ,hz,hc⟩ := (ν.mutuallySingular_singularPart (μ.prod μ)).symm
  refine ⟨Z,hZ,hz,?_⟩
  have he : ν Z = ν.singularPart (μ.prod μ) univ := by
    calc
      _ = (ν.singularPart (μ.prod μ) + (μ.prod μ).withDensity (ν.rnDeriv (μ.prod μ))) Z :=
        congrArg (fun m : Measure (ℝ × ℝ) ↦ m Z) (Measure.haveLebesgueDecomposition_add ν (μ.prod μ))
      _ = ν.singularPart (μ.prod μ) Z := by
        rw [Measure.add_apply, withDensity_absolutelyContinuous _ _ hz, add_zero]
      _ = _ := by rw [← measure_add_measure_compl hZ, hc, add_zero]
  exact congrArg ENNReal.toReal he

theorem GraphLimit.decomposition (h : GraphLimit T ρ)
    (hT : MeasurePreserving T μ μ) (he : Ergodic (Prod.map T T) (μ.prod μ)) :
    ENNReal.ofReal (1 - singularMass ρ) • μ.prod μ +
      (ρ : Measure (ℝ × ℝ)).singularPart (μ.prod μ) = (ρ : Measure (ℝ × ℝ)) := by
  let ν := (ρ : Measure (ℝ × ℝ))
  obtain ⟨c,hc⟩ := he.eq_smul_of_absolutelyContinuous
    ((h.preserves hT).withDensity_rnDeriv (hT.prod hT))
    (withDensity_absolutelyContinuous _ _)
  have hl := Measure.rnDeriv_add_singularPart ν (μ.prod μ)
  rw [show (μ.prod μ).withDensity (ν.rnDeriv (μ.prod μ)) = c • μ.prod μ from hc] at hl
  have hmass := congrArg (fun m : Measure (ℝ × ℝ) ↦ m univ) hl
  rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one,
    show ν univ = 1 from measure_univ] at hmass
  have hfin : c ≠ ⊤ := ne_of_lt ((le_add_right le_rfl).trans_lt (hmass.trans_lt ENNReal.one_lt_top))
  have hr := congrArg ENNReal.toReal hmass
  rw [ENNReal.toReal_add hfin (measure_ne_top _ _), ENNReal.toReal_one] at hr
  have hc' : 1 - singularMass ρ = c.toReal := sub_eq_iff_eq_add.mpr hr.symm
  rwa [hc', ENNReal.ofReal_toReal hfin]


theorem GraphLimit.product_part (h : GraphLimit T ρ)
    (hT : MeasurePreserving T μ μ) (hpm : PM T α) (ha : 0 < α) :
    ENNReal.ofReal (1 - singularMass ρ) • μ.prod μ ≤ (ρ : Measure (ℝ × ℝ)) :=
  (le_add_of_nonneg_right (Measure.zero_le _)).trans_eq
    (h.decomposition hT (hpm.prod_ergodic ha hT))

theorem AlignmentData.of_singular (hT : MeasurePreserving T μ μ)
    (hpm : PM T α) (ha : 0 < α)
    (hpos : ∃ a : ℝ, 0 < a ∧ AttainsNear T a)
    (hextract : ∀ ρ : CouplingSpace, GraphLimit T ρ → AttainsNear T (singularMass ρ)) :
    AlignmentData T := by
  refine AlignmentData.of_graph hT hpos ⟨1 - α, sub_lt_self _ ha, ?_⟩
  intro ρ hρ
  have hr := hextract ρ hρ
  exact ⟨singularMass ρ, hr.bound hT hpm, hr, hρ.product_part hT hpm ha⟩

end PMix
