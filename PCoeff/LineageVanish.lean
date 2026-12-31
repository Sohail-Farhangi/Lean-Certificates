module

public import PCoeff.LineageVoiceTests
public import PMix.MarkedVanish
public import PMix.MarkedParts

/-! # Vanishing of transfers on the off-diagonal part -/
@[expose] public section
noncomputable section

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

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
    {π : Kernel X (Book (n+2))} [IsMarkovKernel π] (h : A.Stream g (R 1) π) :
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
    let F (y : X) := MeasurePreserving (Route.pairMap (A.Frame (g ((R 1)^[i] x)))
      (A.Frame (g y)) (g ((R 1)^[i] x)).val.2.1) (ρ y) (ρ ((R 1)^[i] x))
    change F ((R 1)^[i+1] x)
    rw [Function.iterate_succ_apply']
    exact (hh i).2
  refine or_iff_not_imp_left.mpr fun hn ↦ ?_
  refine P.phase_reject A ht' hf hn (h.tuned x) (exit_nontorsion (h.diffuse x) (h.tuned x)) ?_
  let S := Twist.chain (R 1) (evolve g) x
  have htuned (a : Book (n+2)) (ha : (A.Frame (g x)).Sings a) : P.Tracks (S a) :=
    P.tracks_of_step A ha (fun _ ↦ rfl)
  filter_upwards [hx,h.sings x] with a ha ha'
  filter_upwards [ha,h.sings x] with b hb hb'
  have hz := P.tracks_quotient (htuned _ ha') (htuned _ hb')
  refine ⟨_,rfl,hz,hb.1,?_⟩
  intro i hi
  have ht₀ : (x,quotient a b) ∈ A.trial g p H.kernel i := fun q ↦ hi q
  exact (hb.2 i ht₀).mono fun j hj ↦ A.trial_good L.obs (hz.1 j) hj

end Admitted
end PMix.Lineage.Atlas
end

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

open PMix.Twist PMix.Sectors PMix.Isolation


namespace Reel
open PMix.Sectors
variable {Y : Type*} [MeasurableSpace Y] {A : U.Admitted ω D δ} (B : Reel A Y)

variable {κ : Kernel Y Graph} [IsMarkovKernel κ] {m : Measure Y}

open Admitted


variable {π : Kernel Y (Book (n+2))} [IsMarkovKernel π]

omit [IsMarkovKernel π] in
theorem lift_stream (hs : A.Stream B.state B.step π) :
    A.Stream B.chart (B.level 1) (π.comap B.key B.mkey) where
  tuned x := hs.tuned (B.key x)
  sings x := hs.sings (B.key x)
  diffuse x := hs.diffuse (B.key x)
  push x := by
    rw [B.lone]
    change MeasurePreserving _ (π (B.key x)) (π (B.key (B.advance x)))
    rw [B.key_forward]
    exact hs.push _

variable [IsProbabilityMeasure m] [StandardBorelSpace Y] [Nonempty Y]

theorem mark_decomp (h : B.Family m κ) (hs : A.Stream B.state B.step π) :
    ∀ᵐ y ∂m, ∃ L : Kernel B.Space (B.pair y),
      IsMarkovKernel L ∧ L ∘ₘ B.lifted κ y = B.inside κ y ∧
        ∀ᵐ x ∂B.lifted κ y, A.Vanish (B.state y) (L x) (π y) := by
  let H := B.frame (B.assembled h)
  have : Nonempty B.Space := ⟨B.pin (Classical.arbitrary Y) 0⟩
  have hl := A.vanish_recording H B.recoding (B.lift_stream hs)
  have he := component_identity H (Eventually.of_forall (B.lifted_key κ))
  filter_upwards [he,Measure.ae_ae_of_ae_comp hl] with y hy hl'
  refine ⟨B.parts y H.kernel,B.parts_prob _ _,B.parts_total y H.kernel hy,?_⟩
  filter_upwards [hl',B.lifted_key κ y] with x hx hk
  rw [B.parts_at,← hk]
  exact hx

end Reel
end PMix.Lineage.Atlas
end
