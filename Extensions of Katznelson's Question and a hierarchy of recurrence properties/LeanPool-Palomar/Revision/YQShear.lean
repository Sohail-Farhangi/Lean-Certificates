module
public import Revision.YQTensor
public import Revision.ZMCoordinates
public import Revision.YTBase

/-! The skew action preserves product measure; its finite tuples and base matrices have explicit representatives. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Fibres
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
open Averaging.ZeroMean Averaging.ZeroMean.Realized
open HaarFrames Reduction
variable {K : Type} [MetricSpace K] [CompactSpace K] [Group K] [IsTopologicalGroup K]
  [MeasurableSpace K] [BorelSpace K] {ν : Measure K} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
variable {Z Y : Process} (a : Raw Z K) (p : Packet K)

theorem step_mp (ν : Measure K) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] (j : ℤ) :
    MeasurePreserving (skew Z a.c j) (Z.μ.prod ν) (Z.μ.prod ν) := by
  have hf : Measurable (Function.uncurry (fun z k => a.c j z * k)) :=
    ((a.meas _).comp measurable_fst).mul measurable_snd
  exact (Z.mp j).skew_product hf
    (Eventually.of_forall fun z => (measurePreserving_mul_left ν (a.c j z)).map_eq)

def entry (n : ℤ) (i j : p.I) : B Z.μ :=
  B.make Z.μ (fun z => p.a i j (a.c n z)) ((p.a i j).continuous.measurable.comp (a.meas n))
    ⟨‖p.a i j‖,fun _ => (p.a i j).norm_coe_le_norm _⟩

omit [IsTopologicalGroup K] in
theorem entry_ae (n : ℤ) (i j : p.I) :
    (entry a p n i j).rep =ᵐ[Z.μ] fun z => p.a i j (a.c n z) := B.make_rep

def coord (ν : Measure K) [IsProbabilityMeasure ν] (Z : Process) (i : p.I) :=
  snd Z.μ ν (lift ν (p.u i))

omit [IsTopologicalGroup K] [ν.IsMulLeftInvariant] in
theorem coord_ae (Z : Process) (i : p.I) :
    (coord p ν Z i).rep =ᵐ[Z.μ.prod ν] (fun z => p.u i z.2) :=
  (B.pull_ae measurePreserving_snd _).trans
    ((lift_ae _).comp_tendsto measurePreserving_snd.quasiMeasurePreserving.tendsto_ae)

end Katznelson.Lifting.Fibres
end
