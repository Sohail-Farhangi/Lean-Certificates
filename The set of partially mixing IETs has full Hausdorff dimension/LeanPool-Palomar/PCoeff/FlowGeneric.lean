module

public import PCoeff.FlowReturn
public import PCoeff.InletPos

/-! # Generic height separation for every suspension chart -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Traverse
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock Matrix
open scoped Matrix Classical
variable {k n m : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {i j o w : Fin k}
  {x y z f τ : Fin k → ℝ} {A B U : List (Fin k)}
  {a b c d s t u : ℝ} {G F : Set ℝ}


def levelCost (p : Rows (Fin k)) (f : Fin k → ℝ) : (Fin k → ℝ) →ₗ[ℝ] ℝ where
  toFun z := row p z ⬝ᵥ f
  map_add' a b := by rw [map_add,add_dotProduct]
  map_smul' a b := by simp [smul_dotProduct]

theorem separation (hp : p.Valid) (f : Fin k → ℝ) :
    ∀ᵐ z ∂volume, height p z ⬝ᵥ f = 0 → height p f = 0 := by
  by_cases hf : height p f = 0
  · exact Eventually.of_forall fun _ _ ↦ hf
  have hn : LinearMap.ker (levelCost p f) ≠ ⊤ := by
    intro he
    apply hf
    have hh : form p *ᵥ f = 0 := by
      funext i
      have hh : (Pi.single i 1 : Fin k → ℝ) ∈ LinearMap.ker (levelCost p f) :=
        by rw [he]; exact Submodule.mem_top
      change height p (Pi.single i 1) ⬝ᵥ f = 0 at hh
      rw [← applied,← dotProduct_mulVec,single_dotProduct,one_mul] at hh
      exact hh
    rwa [← vecMul_transpose,skew hp,vecMul_neg,applied,neg_eq_zero] at hh
  apply ae_iff.mpr
  exact measure_mono_null (t := (LinearMap.ker (levelCost p f) : Set (Fin k → ℝ)))
    (fun z hz ↦ (not_imp.mp hz).1) (Measure.addHaar_submodule volume _ hn)

theorem separated (hp : p.Valid) : ∀ᵐ z ∂volume, Separated p (height p z) := by
  simp only [Separated,ae_all_iff]
  intro A B
  filter_upwards [separation hp (vector A - vector B)] with z hz he
  exact hz (by rw [dotProduct_sub]; exact sub_eq_zero.mpr he)

end Traverse
end PMix.Fixed
