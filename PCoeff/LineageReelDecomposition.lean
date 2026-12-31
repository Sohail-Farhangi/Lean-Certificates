module

public import PCoeff.LineageReelInside
public import PCoeff.LineageSeparation
public import PMix.ReelComponents
public import PMix.ReelLadder
public import PMix.ReelParts
public import PMix.ReelDecomposition

/-! # Decomposition of recurrent samples into separated components -/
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


namespace Reel
open PMix.Sectors
variable {Y : Type*} [MeasurableSpace Y] {A : U.Admitted ω D δ} (B : Reel A Y)

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    {m : Measure Y} [IsProbabilityMeasure m] {κ : Kernel Y X} [IsMarkovKernel κ]
    {w : X → Y} {I : Type*} {T : I → X → X} {R : ℤ → X → X}

theorem component_identity [Countable I] [MeasurableEq Y]
    (H : Components.Frame (κ ∘ₘ m) T w R)
    (hw : ∀ᵐ y ∂m, ∀ᵐ x ∂κ y, w x = y) :
    H.kernel ∘ₖ κ =ᵐ[m] κ := by
  apply pinned_unique H.base hw
  · have h : ∀ᵐ x ∂(κ ∘ₘ m), ∀ᵐ a ∂H.kernel x, w a = w x :=
      H.split.mono fun _ hx ↦ hx.2.2.1
    filter_upwards [hw,Measure.ae_ae_of_ae_comp h] with y hy hh
    refine Kernel.ae_comp_of_ae_ae (measurableSet_eq_fun H.base measurable_const) ?_
    filter_upwards [hy,hh] with x hx ha
    exact ha.mono fun a he ↦ he.trans hx
  rw [← Measure.comp_assoc,kernel_barycenter]

theorem lifted_key [MeasurableEq Y] (κ : Kernel Y Graph) [IsMarkovKernel κ] (y : Y) :
    ∀ᵐ x ∂B.lifted κ y, B.key x = y := by
  rw [B.lifted_eq]
  refine (ae_map_iff (B.mpin_y _).aemeasurable (measurableSet_eq_fun B.mkey
    measurable_const)).mpr ?_
  exact .of_forall fun _ ↦ rfl

end Reel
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
  let F (y : X) := MeasurePreserving (Route.pairMap (A.Frame (g ((R 1)^[i] x)))
    (A.Frame (g y)) (g ((R 1)^[i] x)).val.2.1) (ρ y) (ρ ((R 1)^[i] x))
  change F ((R 1)^[i+1] x)
  rw [Function.iterate_succ_apply']
  exact (hh i).2.2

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


namespace Reel
open PMix.Sectors
variable {Y : Type*} [MeasurableSpace Y] {A : U.Admitted ω D δ} (B : Reel A Y)

variable {κ : Kernel Y Graph} [IsMarkovKernel κ] {m : Measure Y}

def parts (y : Y) (H : Kernel B.Space B.Space) :=
  H.map (A.sample (B.state y) B.view)

theorem parts_at (y : Y) (H : Kernel B.Space B.Space) (x : B.Space) :
    B.parts y H x = (H x).map (A.sample (B.state y) B.view) :=
  Kernel.map_apply _ (A.msample _ B.mview) _

theorem parts_prob (y : Y) (H : Kernel B.Space B.Space) [IsMarkovKernel H] :
    IsMarkovKernel (B.parts y H) := by
  constructor
  intro x
  rw [B.parts_at]
  constructor
  rw [Measure.map_apply (A.msample _ B.mview) MeasurableSet.univ,preimage_univ,measure_univ]

theorem parts_total (y : Y) (H : Kernel B.Space B.Space)
    (h : H ∘ₘ B.lifted κ y = B.lifted κ y) :
    B.parts y H ∘ₘ B.lifted κ y = B.inside κ y := by
  rw [parts,← Measure.map_comp _ _ (A.msample _ B.mview),h,
    ← (B.at_preserves κ y).map_eq,Measure.map_map (A.msample _ B.mview) (B.at_meas y)]
  have he : A.sample (B.state y) B.view ∘ B.atKey y = id := funext (B.read_put y)
  rw [he,Measure.map_id]

end Reel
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


namespace Reel
open PMix.Sectors
variable {Y : Type*} [MeasurableSpace Y] {A : U.Admitted ω D δ} (B : Reel A Y)

variable {κ : Kernel Y Graph} [IsMarkovKernel κ] {m : Measure Y}

variable [IsProbabilityMeasure m] [StandardBorelSpace Y] [Nonempty Y]

theorem decomposition (h : B.Family m κ) :
    ∃ b > 0, ∀ᵐ y ∂m, ∃ L : Kernel B.Space (B.pair y),
      IsMarkovKernel L ∧ L ∘ₘ B.lifted κ y = B.inside κ y ∧
        ∀ᵐ x ∂B.lifted κ y, A.Ladder b (B.state y) (L x) := by
  let H := B.frame (B.assembled h)
  have : Nonempty B.Space := ⟨B.pin (Classical.arbitrary Y) 0⟩
  obtain ⟨b,hb,hl⟩ := A.ladder_recording H B.recoding
  have he := component_identity H (Eventually.of_forall (B.lifted_key κ))
  refine ⟨b,hb,?_⟩
  filter_upwards [he,Measure.ae_ae_of_ae_comp hl] with y hy hl'
  refine ⟨B.parts y H.kernel,B.parts_prob _ _,B.parts_total y H.kernel hy,?_⟩
  filter_upwards [hl',B.lifted_key κ y] with x hx hk
  rw [B.parts_at,← hk]
  exact hx

end Reel
end PMix.Lineage.Atlas
end
