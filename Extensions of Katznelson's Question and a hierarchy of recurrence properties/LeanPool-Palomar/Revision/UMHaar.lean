module
public import Revision.UMVector
public import Revision.Distribute

/-! Projection to the commutant by compact group averaging. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions
open Finset
open Set Filter Topology Function NilBohr NilBohr.Alweiss Witness


namespace Curves
open NormedSpace

open MeasureTheory
namespace Model
variable {K E : Type} [Group K] [TopologicalSpace K] [NormedRing E]
    [NormedAlgebra ℝ E] [CompactSpace K] [IsTopologicalGroup K]
    [MeasurableSpace K] [BorelSpace K] (ρ : Model K E)

def action (k : K) : E →ₗ[ℝ] E where
  toFun v := ρ.rep k * v * ρ.rep k⁻¹
  map_add' _ _ := by rw [mul_add,add_mul]
  map_smul' _ _ := by rw [mul_smul_comm,smul_mul_assoc]; rfl

omit [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
theorem cont_act (v : E) : Continuous (fun k => ρ.action k v) :=
  (ρ.cont.mul continuous_const).mul (ρ.cont.comp continuous_inv)

variable (μ : Measure K) [IsProbabilityMeasure μ]

theorem int_act (v : E) : Integrable (fun k => ρ.action k v) μ :=
  (ρ.cont_act v).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def average : E →ₗ[ℝ] E where
  toFun v := ∫ k, ρ.action k v ∂μ
  map_add' v w := by simp only [map_add,integral_add (ρ.int_act μ v) (ρ.int_act μ w)]
  map_smul' c v := by simp only [map_smul,integral_smul,RingHom.id_apply]

variable [FiniteDimensional ℝ E] [CompleteSpace E]

theorem central [μ.IsMulLeftInvariant] (v : E) (b : K) :
    Commute (ρ.average μ v) (ρ.rep b) := by
  have he : ρ.action b (ρ.average μ v) = ρ.average μ v := by
    let D := (ρ.action b).toContinuousLinearMap
    change D (∫ k, ρ.action k v ∂μ) = _
    rw [← D.integral_comp_comm (ρ.int_act μ v)]
    refine Eq.trans ?_ (integral_mul_left_eq_self (μ:=μ) (fun k => ρ.action k v) b)
    apply integral_congr_ae
    filter_upwards with k
    change ρ.rep b * (ρ.rep k * v * ρ.rep k⁻¹) * ρ.rep b⁻¹ =
      ρ.rep (b*k) * v * ρ.rep (b*k)⁻¹
    simp only [mul_inv_rev,map_mul,mul_assoc]
  change ρ.rep b * (ρ.average μ v) * ρ.rep b⁻¹ = _ at he
  have hm := congrArg (fun x => x * ρ.rep b) he
  simpa only [mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one] using! hm.symm


theorem avg_in {D : Type} [Fintype D] (W : Submodule ℝ (D → E)) (u : D → E)
    (h : ∀ k, (fun i => ρ.action k (u i)) - u ∈ W) :
    (fun i => ρ.average μ (u i)) - u ∈ W := by
  let g : K → D → E := fun k i => ρ.action k (u i)
  have hg : Integrable g μ := (continuous_pi fun i => ρ.cont_act (u i)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hi : (∫ k, g k ∂μ) = fun i => ρ.average μ (u i) := by
    ext1 i
    exact ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : D => E) i).integral_comp_comm hg).symm
  rw [← hi]
  by_contra he
  obtain ⟨φ,hφ,hk⟩ := Submodule.exists_le_ker_of_notMem he
  apply hφ
  have hh : (∫ k, g k - u ∂μ) = (∫ k, g k ∂μ) - u := by
    rw [integral_sub hg (integrable_const _),integral_const,probReal_univ,one_smul]
  rw [← hh]
  let ψ := φ.toContinuousLinearMap
  change ψ _ = 0
  have hgu : Integrable (fun k => g k - u) μ := hg.sub (integrable_const u)
  rw [← ψ.integral_comp_comm hgu]
  have hx : ∀ k, ψ (g k - u) = 0 := fun k => hk (h k)
  simp only [hx,integral_zero]

end Model

end Curves

end Katznelson.Expressions
end
