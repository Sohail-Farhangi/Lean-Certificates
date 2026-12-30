module

public import Sharp.Density
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Integrable incidence and edge averages -/

@[expose] public section

noncomputable section
open Finset MeasureTheory Real

namespace Sharp

open scoped Classical

variable {n : ℕ} {Ω : Type*}

def incidence (U : Cube n → Set Ω) (x : Ω) : Finset (Cube n) :=
  univ.filter fun v => x ∈ U v

@[simp] theorem mem_incidence {U : Cube n → Set Ω} {x : Ω} {v : Cube n} :
    v ∈ incidence U x ↔ x ∈ U v := by simp [incidence]

theorem incidence_id (U : Cube n → Set Ω) :
    (fun x => dens (incidence U x)) =
    fun x => (∑ v, (U v).indicator (fun _ => (1:ℝ)) x) / 2^n := by
  funext x
  simp [dens, incidence, Set.indicator]

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem incidence_integral {U : Cube n → Set Ω} {a : ℝ}
    (hm : ∀ v, MeasurableSet (U v)) (ha : ∀ v, μ.real (U v) = a) :
    Integrable (fun x => dens (incidence U x)) μ ∧ (∫ x, dens (incidence U x) ∂μ) = a := by
  have hi : ∀ v ∈ (univ : Finset (Cube n)), Integrable ((U v).indicator (fun _ => (1:ℝ))) μ :=
    fun v _ => (integrable_const _).indicator (hm v)
  rw [incidence_id]
  refine ⟨(integrable_finsetSum _ hi).div_const _,?_⟩
  rw [integral_div, integral_finsetSum _ hi]
  simp_rw [fun i => integral_indicator_const (μ := μ) (1:ℝ) (hm i), ha, smul_eq_mul, mul_one]
  exact avg_const (n := n) _

theorem edge_integral {U : Cube n → Set Ω} {M : ℝ} {d : ℕ} (hd : d ≤ n)
    (hm : ∀ v, MeasurableSet (U v))
    (he : ∀ u v, distH u v = d → μ.real (U u ∩ U v) ≤ M) :
    Integrable (fun x => edgeProb (incidence U x) d) μ ∧
    (∫ x, edgeProb (incidence U x) d ∂μ) ≤ M := by
  let F := fun e : Cube n × Cube n => U e.1 ∩ U e.2
  have e : (fun x => edgeProb (incidence U x) d) =
      fun x => (∑ z ∈ edges n d, (F z).indicator (fun _ => (1:ℝ)) x) /
        (2^n*(n.choose d:ℝ)) := by
    funext x
    simp [edgeProb, within, F, Set.indicator]
  have hf (z) : MeasurableSet (F z) := (hm _).inter (hm _)
  have hi : ∀ z ∈ edges n d, Integrable ((F z).indicator (fun _ => (1:ℝ))) μ :=
    fun z _ => (integrable_const _).indicator (hf z)
  rw [e]
  refine ⟨(integrable_finsetSum _ hi).div_const _,?_⟩
  rw [integral_div, integral_finsetSum _ hi]
  simp_rw [fun i => integral_indicator_const (μ := μ) (1:ℝ) (hf i), smul_eq_mul, mul_one]
  have hc : (0:ℝ) < n.choose d := by exact_mod_cast Nat.choose_pos hd
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ _ ∈ edges n d, M := by
      apply sum_le_sum
      rintro ⟨u,v⟩ h
      exact he u v (mem_edges.mp h)
    _ = _ := by rw [sum_const, ed_count, nsmul_eq_mul]; push_cast; ring

end Sharp
