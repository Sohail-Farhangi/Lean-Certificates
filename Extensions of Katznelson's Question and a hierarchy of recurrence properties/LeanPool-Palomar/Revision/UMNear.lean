module
public import Revision.UMFollows
public import Revision.UMPower
public import Revision.UNMat

/-! Local exponential representatives obtained using a determining observation window. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace RegisterAction
open scoped Pointwise
namespace Stability
open Curves NormedSpace
variable {A : Register} {K E : Type} [Group K] [MetricSpace K] [NormedRing E]
    [NormedAlgebra ℝ E] [CompleteSpace E] [CompactSpace K] [IsTopologicalGroup K]
    (P : Pack A K) (ρ : Model K E)
variable [FiniteDimensional ℝ E]

variable [ProperSpace E]

omit [CompactSpace K] [IsTopologicalGroup K] [FiniteDimensional ℝ E]
    [ProperSpace E] [CompleteSpace E] [NormedAlgebra ℝ E] in
theorem obs (F : Set A.Row) :
    Tendsto (fun (x : Array A K) (i : F) => ρ.rep (x i.val)) (𝓝 1) (𝓝 1) := by
  apply tendsto_pi_nhds.mpr
  intro i
  simpa [Function.comp_def] using! (ρ.cont.comp (continuous_apply i.val)).continuousAt
    (x:=(1 : Array A K)) |>.tendsto

include ρ in
theorem near_exp : ∀ᶠ x in 𝓝 (1 : Array A K), x ∈ L P →
    ∃ v ∈ ρ.lie (L P) (closed_L P), ∃ y ∈ L P, (∀ r, ρ.rep (y r) = exp (v r)) ∧
      Rel P x y := by
  obtain ⟨F,hf,hd⟩ := determining P (unitary_nss ρ.rep ρ.cont ρ.faith ρ.unitary)
  let _ : Fintype F := hf.fintype
  let M := ρ.matrix (L P) (closed_L P) F
  filter_upwards [(obs ρ F).eventually M.local_log,(obs ρ F).eventually exp_ln]
    with x ht he hx
  obtain ⟨v,hv,hw⟩ := ρ.realize _ _ (ht ⟨⟨x,hx⟩,rfl⟩)
  obtain ⟨y,hy,hy'⟩ := ρ.section_exp _ _ hv 1
  simp only [one_smul] at hy'
  refine ⟨v,hv,y,hy,hy',agree P hd hx hy ?_⟩
  intro i hi
  have hh := congrFun he (⟨i,hi⟩ : F)
  rw [Model.per_slot] at hh
  apply ρ.faith
  rw [hy',hw ⟨i,hi⟩]
  exact hh.symm


end Stability

end RegisterAction

end Katznelson.Lifting
end
