module
public import Revision.AWMean

/-! Limits of scalar sequences and limits of means on an arbitrary set. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Weight Degree Clock
open scoped ComplexConjugate
namespace Walsh

def along : Filter ℕ := (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ)
instance : NeBot along := by unfold along; infer_instance
theorem down : along ≤ atTop := Ultrafilter.of_le _

def endVal (f : ℕ → ℝ) := along.limUnder f

theorem end_limit {f : ℕ → ℝ} (hf : Bnd f) : Tendsto f along (𝓝 (endVal f)) := by
  obtain ⟨c,hc⟩ := hf
  let v := Ultrafilter.map f (Ultrafilter.of (atTop : Filter ℕ))
  have he : (v : Filter ℝ) ≤ 𝓟 (Set.Icc (-c) c) := by
    apply le_principal_iff.mpr
    change ∀ᶠ n in along, f n ∈ Set.Icc (-c) c
    exact Eventually.of_forall fun n => abs_le.mp (hc n)
  obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds v he
  have ht : Tendsto f along (𝓝 x) := hx
  rwa [endVal,ht.limUnder_eq]

namespace Mean
variable {X : Type} (M : ℕ → Mean X)

theorem trend {f : X → ℝ} (hf : Bnd f) :
    Tendsto (fun i => (M i).E f) along (𝓝 (endVal fun i => (M i).E f)) := by
  obtain ⟨c,hc⟩ := hf
  exact end_limit ⟨c,fun i => (M i).bound hc⟩

def converge : Mean X where
  E f := endVal fun i => (M i).E f
  const c := by
    simp only [const,endVal]
    exact tendsto_const_nhds.limUnder_eq
  add hf hg := by
    have h := (trend M hf).add (trend M hg)
    simp_rw [add _ hf hg]
    exact h.limUnder_eq
  scale hf c := by
    have h := (trend M hf).const_mul c
    simp_rw [scale _ hf]
    exact h.limUnder_eq
  mono hf hg h := le_of_tendsto_of_tendsto (trend M hf) (trend M hg)
    (Eventually.of_forall fun i => (M i).mono hf hg h)

end Mean
end Walsh

end Katznelson.Lifting.Averaging
end
