module

public import PMix.ProbeRecording
public import PMix.ReelLadder

/-! # Separation for all measurable events on a typical component -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ} {D : Settings U.family.A}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] (A : U.Admitted ω D δ)

namespace Admitted
variable {g : X → U.states ω} {p : X → Graph}

variable [StandardBorelSpace X] [Nonempty X] {Y : Type*} [MeasurableSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {w : X → Y}
    {I : Type*} {T : I → X → X} {R : ℤ → X → X}
    (H : Components.Frame μ T w R) [Countable I] [MeasurableEq Y]


def Firm (u : U.states ω) (ν : Measure (A.Frame u).Pair) :=
  A.Joining u ν ∧ ((∀ᵐ q ∂ν, q.1 = q.2) ∨
    ∀ e : ℝ, 0 < e → ∃ b > 0,
      ∀ E : Set (A.Frame u).Points, MeasurableSet E → ∀ t : ℝ, 0 ≤ t →
      e < (A.Frame u).area.real ((A.Frame u).fault E t) →
      b < ν.real ((A.Frame u).clash E))

theorem firm_recording {τ : I → X → ℝ} (L : A.Recording μ w R T g p τ) :
    ∀ᵐ x ∂μ, A.Firm (g x) (A.sampled g p H.kernel x) := by
  let a : ℕ → ℝ := fun j ↦ 1/((j:ℝ)+1)
  have ha (j : ℕ) : 0 < a j := by unfold a; positivity
  choose b hb h using fun j ↦ A.firmAt_recording H L (ha j)
  filter_upwards [ae_all_iff.mpr h] with x hx
  refine ⟨(hx 0).1,or_iff_not_imp_left.mpr ?_⟩
  intro hn e he
  have ht : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨j,hj⟩ := (ht.eventually (gt_mem_nhds he)).exists
  exact ⟨b j,hb j,fun E hm t ht hw ↦ (Or.resolve_left (hx j).2 hn) E hm t ht (hj.trans hw)⟩

end Admitted
end PMix.Reversal.Atlas
