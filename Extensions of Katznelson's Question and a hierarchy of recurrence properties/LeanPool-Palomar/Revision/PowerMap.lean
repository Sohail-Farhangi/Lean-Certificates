module
public import Revision.Shell

/-! Changing the speed of both angular coordinates without changing the radii. -/
@[expose] public section
noncomputable section
namespace Katznelson.Sampler
open Finset
open Set TopologicalSpace Filter Topology Spin Sphere CompactGrid MeasureTheory


theorem raise (N : ℕ) :
    ∃ E : Spin → Spin, Continuous E ∧ ∀ t z, E (rot t * z) = rot (N • t) * E z := by
  let f (x : Params) : Params := (x.1,N • x.2.1,N • x.2.2)
  have hf : Continuous f := continuous_fst.prodMk
    ((continuous_snd.fst.nsmul _).prodMk (continuous_snd.snd.nsmul _))
  have hc (x y : Params) (h : flatten x = flatten y) : flatten (f x) = flatten (f y) := by
    obtain ⟨ht,hu,hv⟩ := flatten_fiber x y h
    change chart.q x.1 (N • x.2.1) (N • x.2.2) = chart.q y.1 (N • y.2.1) (N • y.2.2)
    rw [← ht]
    by_cases h0 : x.1 = 0
    · rw [h0,hu (by rw [h0]; exact zero_ne_one),chart.left _ _ (N • y.2.2)]
    by_cases h1 : x.1 = 1
    · rw [h1,hv h0,chart.right _ _ (N • y.2.1)]
    rw [hu h1,hv h0]
  obtain ⟨E,he,h⟩ := compact_descent flatten_cont flatten_onto (flatten_cont.comp hf) hc
  refine ⟨E,he,fun t z => ?_⟩
  obtain ⟨x,rfl⟩ := flatten_onto z
  rw [← flatten_shift,h,h,Function.comp_apply,Function.comp_apply,← flatten_shift]
  simp [f,shiftPhase,smul_add]

theorem rot_zero : rot 0 = 1 := by
  exact mul_right_cancel (show rot 0 * rot 0 = 1 * rot 0 by rw [one_mul,← rot_add,zero_add])

end Katznelson.Sampler
end
