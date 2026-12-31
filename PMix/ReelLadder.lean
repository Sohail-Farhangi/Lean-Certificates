module

public import PMix.ReelComponents

/-! # Separated joining components with all their future scales -/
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

def Isolated (b : ℝ) (u : U.states ω) (ν : Measure (A.Frame u).Pair) : Prop :=
  A.Joining u ν ∧ ((∀ᵐ q ∂ν, q.1 = q.2) ∨
    ∀ i : Fin (n+2), b < ν.real ((A.Frame u).clash (A.target u i)))

def Ladder (b : ℝ) (u : U.states ω) (ν : Measure (A.Frame u).Pair) : Prop :=
  ∃ P : U.Path ω, ∃ J : P.Law A, P.Transport A J ∧
    (∀ j, A.Isolated b (P.pt j) (J j)) ∧
    (⟨u,ν⟩ : Σ z, Measure (A.Frame z).Pair) = ⟨P.pt 0,J 0⟩

theorem ladder_recording {τ : I → X → ℝ} (L : A.Recording μ w R T g p τ) :
    ∃ b > 0, ∀ᵐ x ∂μ, A.Ladder b (g x) (A.sampled g p H.kernel x) := by
  obtain ⟨b,hb,h⟩ := A.separated_recording H L
  have ht := A.stack_law H L.obs L.freeze L.link L.stack
  have hr := ae_all_iff.mpr fun i : ℕ ↦ ((H.levels 1).iterate i).quasiMeasurePreserving.ae
    (L.link.and (h.and ht))
  refine ⟨b,hb,?_⟩
  filter_upwards [hr] with x hh
  let P : U.Path ω := ⟨fun i ↦ g ((R 1)^[i] x),fun i ↦ by
    rw [Function.iterate_succ_apply']
    exact (hh i).1⟩
  let ρ := A.sampled g p H.kernel
  let J : P.Law A := fun j ↦ ρ ((R 1)^[j] x)
  refine ⟨P,J,?_,fun i ↦ (hh i).2.1,rfl⟩
  intro i
  let F (y : X) := MeasurePreserving (Return.pairMap (A.Frame (g ((R 1)^[i] x)))
    (A.Frame (g y)) (g ((R 1)^[i] x)).val.2.1) (ρ y) (ρ ((R 1)^[i] x))
  change F ((R 1)^[i+1] x)
  rw [Function.iterate_succ_apply']
  exact (hh i).2.2

end Admitted
end PMix.Reversal.Atlas
