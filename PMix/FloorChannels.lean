module

public import PMix.FloorCondition

/-! # Countably many probabilities sufficient for all floor tests -/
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


open Set PMix.Cascade
open scoped ENNReal Topology


def interiorLaw (p : ℕ) (I : Fin (n+2)) (a : ℕ) :=
  (P.floorLaw p I a).restrict (Set.Ioo 0 1)

instance interior_finite (p : ℕ) (I : Fin (n+2)) (a : ℕ) :
    IsFiniteMeasure (P.interiorLaw p I a) := by unfold interiorLaw; infer_instance

abbrev Channel := { i : ℕ × Fin (n+2) × ℕ //
  i.2.2 < P.clock i.1 i.2.1 ∧ P.interiorLaw i.1 i.2.1 i.2.2 Set.univ ≠ 0 }

def channels (i : P.Channel) : ProbabilityMeasure ℝ := standardize i.property.2

theorem channels_diffuse (i : P.Channel) :
    Diffuse (P.channels i) (height A h ω) :=
  standardize_diffuse (P.floor_diffuse i.property.1) i.property.2

theorem channels_limit {g : ℕ → ℝ → ℝ} (ha : a < P.clock p I)
    (hl : ∀ i, Tendsto (fun j ↦ ∫ t, g j t ∂(P.channels i : Measure ℝ)) atTop (𝓝 0)) :
    Tendsto (fun j ↦ ∫ t, g j t ∂P.interiorLaw p I a) atTop (𝓝 0) := by
  by_cases h : P.interiorLaw p I a Set.univ = 0
  · have he : P.interiorLaw p I a = 0 := Measure.measure_univ_eq_zero.mp h
    simp only [he,integral_zero_measure]
    exact tendsto_const_nhds
  let i : P.Channel := ⟨(p,I,a),ha,h⟩
  have ht := (hl i).const_mul ((P.interiorLaw p I a).real Set.univ)
  rw [mul_zero] at ht
  exact ht.congr fun j ↦ (standardize_integral h (g j)).symm

end PMix.Reversal.Chain
