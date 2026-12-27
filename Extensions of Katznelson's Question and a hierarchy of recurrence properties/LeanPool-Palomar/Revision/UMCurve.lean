module
public import Revision.UMGlobal
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Taking the derivative of a curve of configurations. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions
open Finset
open Set Filter Topology Function NilBohr NilBohr.Alweiss Witness


namespace Curves
open NormedSpace
namespace Model
variable {K E I : Type} [Group K] [TopologicalSpace K] [NormedRing E]
    [NormedAlgebra ℝ E] [CompleteSpace E] [CompactSpace K] [IsTopologicalGroup K]
    (ρ : Model K E)

variable (B : Subgroup (I → K)) (hc : IsClosed (B : Set (I → K)))

omit [IsTopologicalGroup K] in
theorem differentiates {v : I → E} (x : ℝ → I → K) (hx : ∀ t, x t ∈ B)
    (h0 : x 0 = 1) (hd : ∀ i, HasDerivAt (fun t => ρ.rep (x t i)) (v i) 0) :
    v ∈ ρ.lie B hc := by
  intro F _ t
  let g (s : ℝ) := ρ.view B F ⟨x (s*t),hx _⟩
  have hg : HasDerivAt g (t • fun i : F => v i.val) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    have hr : HasDerivAt (fun s : ℝ => s*t) t 0 := by
      simpa using (hasDerivAt_id' (0:ℝ)).mul_const t
    have he : HasDerivAt (fun s => ρ.rep (x s i.val)) (v i.val) ((0:ℝ)*t) := by
      rw [zero_mul]; exact hd _
    exact he.scomp 0 hr
  apply (ρ.matrix B hc F).generate _ hg (fun s => ⟨⟨x (s*t),hx _⟩,rfl⟩)
  ext1 i
  change ρ.rep (x (0*t) i.val) = 1
  simp [h0]

omit [IsTopologicalGroup K] [CompactSpace K] in
theorem neg_curve {k : K} {v : E} (h : ρ.rep k = exp v) : ρ.rep k⁻¹ = exp (-v) := by
  let +nondep : NormedAlgebra ℚ E := NormedAlgebra.restrictScalars ℚ ℝ E
  have hm : ρ.rep k * exp (-v) = 1 := by rw [h,← exp_add_of_commute (Commute.refl v).neg_right,add_neg_cancel,exp_zero]
  calc
    _ = ρ.rep k⁻¹ * (ρ.rep k * exp (-v)) := by rw [hm,mul_one]
    _ = _ := by rw [← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]

omit [IsTopologicalGroup K] [CompactSpace K] [CompleteSpace E] in
theorem initial {x : ℝ → I → K} {v : I → E}
    (h : ∀ t i, ρ.rep (x t i) = exp (t • v i)) : x 0 = 1 := by
  ext1 i
  apply ρ.faith
  simp [h]

end Model

end Curves

end Katznelson.Expressions
end
