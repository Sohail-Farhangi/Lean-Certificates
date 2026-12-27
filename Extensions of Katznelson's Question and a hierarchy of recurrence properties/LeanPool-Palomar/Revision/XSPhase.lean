module
public import Revision.XSDelta

/-! Equation (21.2), including the consequence for unit eigenvalues, in complex exponential notation. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock Weight

variable {V : Times}

theorem Windows.complex_turn (hv : Windows V) (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ n : ℕ → ℤ, (∀ i, n i ∈ V i) ∧
      Tendsto (fun i => z^(1+n i)) atTop (𝓝 1) := by
  let a : Circle := ⟨z, by change z ∈ Metric.sphere (0 : ℂ) 1; simpa [Metric.mem_sphere] using hz⟩
  obtain ⟨n,hn,he⟩ := hv.hits a
  refine ⟨fun i => n i,hn,?_⟩
  have hf := (continuous_subtype_val.tendsto (1 : Circle)).comp he
  change Tendsto (fun i => ((a^(n i+1) : Circle) : ℂ)) atTop (𝓝 ((1:Circle) : ℂ)) at hf
  simp only [Circle.coe_pow,Circle.coe_one] at hf
  change Tendsto (fun i => (a : ℂ) ^ (1+(n i:ℤ))) atTop (𝓝 1)
  simpa only [← zpow_natCast,Nat.cast_add,Nat.cast_one,add_comm _ (1:ℤ)] using hf

theorem Windows.trivial_phase (hv : Windows V) {z : ℂ} (hz : ‖z‖ = 1)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ v ∈ V i, dist (z^v) 1 < ε) : z = 1 := by
  obtain ⟨n,hn,ht⟩ := hv.complex_turn z hz
  have ha : Tendsto (fun i => z^(n i)) atTop (𝓝 1) :=
    Metric.tendsto_nhds.mpr fun ε he => (h ε he).mono fun i hi => hi _ (hn i)
  have h0 : z ≠ 0 := by
    rintro rfl
    simp at hz
  have hb := (tendsto_const_nhds (x:=z)).mul ha
  rw [mul_one] at hb
  exact tendsto_nhds_unique_of_eventuallyEq hb ht (Eventually.of_forall fun i => by
    simp only [zpow_add₀ h0,zpow_one])


end Katznelson.Lifting.Averaging
end
