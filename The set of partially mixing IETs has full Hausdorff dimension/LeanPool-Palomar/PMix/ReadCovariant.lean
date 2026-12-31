module

public import PMix.ReadKernel
public import PMix.ReadProjected

/-! # Freezing the parameters and the action times on a component -/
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

def Runs (u : U.states ω) (t : ℝ) (z z' : Graph) : Prop :=
  (A.Frame u).V.together.move t ((A.Frame u).decode z) = (A.Frame u).decode z'

def Acts (g : X → U.states ω) (p : X → Graph) (S : X → X) (t : X → ℝ) (y : X) :=
  A.Runs (g y) (t y) (p y) (p (S y))

theorem covariant {τ : I → X → ℝ}
    (hg : ∀ x y, w y = w x → g y = g x)
    (ht : ∀ i x y, w y = w x → τ i y = τ i x)
    (hh : ∀ i, ∀ᵐ y ∂μ, A.Acts g p (T i) (τ i) y) :
    ∀ᵐ x ∂μ, ∀ i, A.Covaries g p H.kernel T x i (τ i x) := by
  filter_upwards [H.split,H.keeps (ae_all_iff.mpr hh)] with x hx hv
  intro i
  filter_upwards [hx.2.2.1,hv] with y hy h
  have e := h i
  unfold Acts at e
  rw [hg x y hy,ht i x y hy] at e
  exact e

end Admitted
end PMix.Reversal.Atlas
