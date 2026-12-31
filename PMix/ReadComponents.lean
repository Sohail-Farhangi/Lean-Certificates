module

public import PMix.ReadStack
public import PMix.ReadCovariant
public import PMix.TraceStrip

/-! # The projected ergodic components of a stationary comparison -/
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

structure Joining (u : U.states ω) (ν : Measure (A.Frame u).Pair) : Prop where
  prob : IsProbabilityMeasure ν
  first : ν.map Prod.fst = (A.Frame u).area
  second : ν.map Prod.snd = (A.Frame u).area
  vert : ∀ t : ℝ, MeasurePreserving ((A.Frame u).V.together.move t) ν ν
  erg : (A.Frame u).VErgodic ν
  rigid : ∀ Z : Set ℝ, Z.Countable → (∀ᵐ p ∂ν, (A.Frame u).dy p ∈ Z) →
    ∀ᵐ p ∂ν, p.1 = p.2

variable [StandardBorelSpace X] [Nonempty X] {Y : Type*} [MeasurableSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {w : X → Y}
    {I : Type*} {T : I → X → X} {R : ℤ → X → X}
    (H : Components.Frame μ T w R) [Countable I] [MeasurableEq Y]

structure Recording (A : U.Admitted ω D δ) (μ : Measure X) (w : X → Y)
    (R : ℤ → X → X) (T : I → X → X) (g : X → U.states ω) (p : X → Graph)
    (τ : I → X → ℝ) : Prop where
  geom : Measurable g
  obs : Measurable p
  freeze : ∀ x y, w y = w x → g y = g x
  time : ∀ i x y, w y = w x → τ i y = τ i x
  rat : ∀ q : ℚ, ∃ i, ∀ x, τ i x = q
  act : ∀ i, ∀ᵐ y ∂μ, A.Acts g p (T i) (τ i) y
  link : ∀ᵐ x ∂μ, U.Link (g x).val (g (R 1 x)).val
  stack : ∀ᵐ x ∂μ, A.Stacks g p (R 1) x

theorem components {τ : I → X → ℝ} (L : A.Recording μ w R T g p τ) :
    ∀ᵐ x ∂μ, A.Joining (g x) (A.sampled g p H.kernel x) := by
  have hv := A.covariant H L.freeze L.time L.act
  have hs := A.stack_law H L.obs L.freeze L.link L.stack
  have hu := A.stationary_offsets (H.levels 1) L.link hs
    (j := fun x ↦ (A.Frame (g x)).snapshot)
    (fun x ↦ (A.Frame (g x)).snapshot_emb)
    (A.sampled_tests (κ := H.kernel) L.geom L.obs)
  have hl : ∀ᵐ x ∂μ, ∀ i : ℕ, U.Link (g ((R 1)^[i] x)).val
      (g (R 1 ((R 1)^[i] x))).val :=
    ae_all_iff.mpr fun i ↦ ((H.levels 1).iterate i).quasiMeasurePreserving.ae L.link
  filter_upwards [H.split,hv,hu,hl] with x hx ht hd hlx
  let P : U.Path ω := ⟨fun i ↦ g ((R 1)^[i] x),fun i ↦ by
    rw [Function.iterate_succ_apply']
    exact hlx i⟩
  have hp : IsProbabilityMeasure (A.sampled g p H.kernel x) := A.sampled_prob (g := g) (κ := H.kernel) L.obs x
  have hq (q : ℚ) : ∃ i, A.Covaries g p H.kernel T x i q := by
    obtain ⟨i,hi⟩ := L.rat q
    exact ⟨i,hi x ▸ ht i⟩
  have vp := A.sampled_vertical L.obs hx.1 hq
  have he := A.sampled_ergodic L.obs hx.2.1 (fun i ↦ ⟨_,ht i⟩)
  have hm := @Path.marginals n U ω δ D P A (A.sampled g p H.kernel x) hp vp
  exact ⟨hp,hm.1,hm.2,vp,he,hd inferInstance (by exact hm.1.le.absolutelyContinuous)
    (by exact hm.2.le.absolutelyContinuous) vp he⟩

end Admitted
end PMix.Reversal.Atlas
