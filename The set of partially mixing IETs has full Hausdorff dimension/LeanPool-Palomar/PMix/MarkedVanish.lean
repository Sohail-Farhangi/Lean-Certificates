module

public import PMix.MarkedStream
public import PMix.ProbeFirm
public import PMix.ReelLadder

/-! # Recurrence at a stationary component with its sampled spectral phases -/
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



open PMix.Twist

def Vanish (u : U.states ω) (ν : Measure (A.Frame u).Pair) (π : Measure (Book (n+2))) :=
  (∀ᵐ q ∂ν, q.1 = q.2) ∨ (A.Frame u).Rejects ν π

theorem vanish_recording {τ : I → X → ℝ} (L : A.Recording μ w R T g p τ)
    {π : Kernel X (Book (n+2))} [IsMarkovKernel π] (h : Stream g (R 1) π) :
    ∀ᵐ x ∂μ, A.Vanish (g x) (A.sampled g p H.kernel x) (π x) := by
  have ht := A.stack_law H L.obs L.freeze L.link L.stack
  have hr := ae_all_iff.mpr fun i : ℕ ↦ ((H.levels 1).iterate i).quasiMeasurePreserving.ae
    (L.link.and ht)
  have hu := twins_return (H.levels 1) (evolve_meas L.geom) h.push (quotient_meas (n:=n))
    (A.trial_meas (κ:=H.kernel) L.geom L.obs)
  filter_upwards [hr,hu,A.firm_recording H L] with x hh hx hf
  let P : U.Path ω := ⟨fun i ↦ g ((R 1)^[i] x),fun i ↦ by
    rw [Function.iterate_succ_apply']
    exact (hh i).1⟩
  let ρ := A.sampled g p H.kernel
  let J : P.Law A := fun j ↦ ρ ((R 1)^[j] x)
  have ht' : P.Transport A J := by
    intro i
    let F (y : X) := MeasurePreserving (Return.pairMap (A.Frame (g ((R 1)^[i] x)))
      (A.Frame (g y)) (g ((R 1)^[i] x)).val.2.1) (ρ y) (ρ ((R 1)^[i] x))
    change F ((R 1)^[i+1] x)
    rw [Function.iterate_succ_apply']
    exact (hh i).2
  refine or_iff_not_imp_left.mpr fun hn ↦ ?_
  refine P.phase_reject A ht' hf hn (h.tuned x) (exit_nontorsion (h.diffuse x) (h.tuned x)) ?_
  let S := Twist.chain (R 1) (evolve g) x
  have htuned (a : Book (n+2)) (ha : Tuned a) : P.Tracks (S a) :=
    P.tracks_of_step A ha (fun _ ↦ rfl)
  filter_upwards [hx,h.tuned x] with a ha ha'
  filter_upwards [ha,h.tuned x] with b hb hb'
  have hz := P.tracks_quotient (htuned _ ha') (htuned _ hb')
  refine ⟨_,rfl,hz,hb.1,?_⟩
  intro i hi
  have ht₀ : (x,quotient a b) ∈ A.trial g p H.kernel i := fun q ↦ hi q
  exact (hb.2 i ht₀).mono fun j hj ↦ A.trial_good L.obs (hz.1 j) hj

end Admitted
end PMix.Reversal.Atlas
