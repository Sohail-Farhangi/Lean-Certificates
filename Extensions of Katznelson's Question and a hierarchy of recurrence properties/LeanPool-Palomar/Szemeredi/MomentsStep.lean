module

public import Szemeredi.MomentsOutput
public import Szemeredi.MomentsEliminate
public import Szemeredi.MomentsFresh
public import Szemeredi.MomentsStable

@[expose] public section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward Set TopologicalSpace
open scoped Topology RealInnerProductSpace
namespace Szemeredi.Moments.Grid
open Szemeredi.Graph (Cell FaceAction box)

variable {Ω J X S : Type*} [mo : MeasurableSpace Ω] {m : MeasurableSpace X} [mx : MeasurableSpace X]
  {μ : Measure Ω} {j : J}

variable [Fintype J] [Semigroup S] [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
  [SecondCountableTopology X] [BorelSpace X]
  {D : FaceAction S J X} {ν : ProbabilityMeasure (Cell J X)}
  {q : Ultrafilter S} {z : Ω → Pair J X}
  (hd : D.consistent ν)
  (hz : MeasurePreserving z μ (Szemeredi.Graph.limit q (D.motion.graph ν) : Measure (Pair J X)))


/-! ## Maximal-node elimination on the actual finite graph

The input law ν may be either the reference or the origin witness law. The
other old observations are measurable in the old variables other than j, and
the other new observations are functions of their corresponding outputs. -/

attribute [local instance] Ultrafilter.mul

variable [IsProbabilityMeasure μ] {W : Type*} [MeasurableSpace W] {u v : Ω → W}
  {F : W × X → ℝ} (hm : m ≤ mx)

omit mo [Fintype J] [Semigroup S] [TopologicalSpace X] [CompactSpace X]
  [MetrizableSpace X] [SecondCountableTopology X] [BorelSpace X] in
theorem newAt_meas : Measurable[MeasurableSpace.comap (Prod.snd ∘ z) inferInstance]
    (newAt z j) :=
  (measurable_pi_apply j).comp (comap_measurable (Prod.snd ∘ z))

include hd hz in
/-- Agreement in the limit graph forces the reference input observable to be
measurable with respect to the other nodes and the recoverable label. -/
theorem reference_meas
    (hrel : Seeds.RelativeTo μ (mx.comap (oldAt z j)) (oldOthers z j)
      (m.comap (oldAt z j)))
    (hu : Measurable[oldOthers z j] u)
    (hv : Measurable[MeasurableSpace.comap (Prod.snd ∘ z) inferInstance] v)
    (hF : Measurable F) {B : ℝ} (hB : ∀ t, ‖F t‖ ≤ B)
    (hstat : ∀ᵐ t ∂μ, F (u t, oldAt z j t) = F (v t, newAt z j t)) :
    AEStronglyMeasurable[oldOthers z j ⊔ (factor (fun s => D.mp s j) q hm).comap
      (oldAt z j)] (fun t => F (u t, oldAt z j t)) μ := by
  have hu' : Measurable[inputs z] u := hu.mono old_inputs le_rfl
  have ha : Measurable[inputs z] (fun t => F (u t, oldAt z j t)) :=
    hF.comp (hu'.prodMk (measurable_iff_comap_le.mpr oldAt_le))
  have hb : Measurable[MeasurableSpace.comap (Prod.snd ∘ z) inferInstance]
      (fun t => F (v t, newAt z j t)) := hF.comp (hv.prodMk newAt_meas)
  have hmem : MemLp (fun t => F (u t, oldAt z j t)) 2 μ :=
    MemLp.of_bound (ha.mono (inputs_le hz.measurable) le_rfl).aestronglyMeasurable B
      (Eventually.of_forall fun _ => hB _)
  let a := hmem.toLp _
  have he : (a : Ω → ℝ) =ᵐ[μ] (fun t => F (u t, oldAt z j t)) := hmem.coeFn_toLp
  have happrox := output_approx hd hz j (f := a)
    (hb.stronglyMeasurable.aestronglyMeasurable.congr (he.trans hstat).symm)
  have hf := fresh_of_relative (old_mp hd hz j) hm (old_le hz.measurable) hrel
  exact ((data hd hz j).measurable_remaining hf
    (ha.stronglyMeasurable.aestronglyMeasurable.congr he.symm) happrox).congr he

variable {P T : Type*} [MeasurableSpace P] [MeasurableSpace T]
  {parent : X → P} {sample : P × T → X} {τ : Measure T} [IsProbabilityMeasure τ]
  {r : Ω → X}

include hd hz in
/-- One step of the moment induction. The hypotheses about redrawing are
separated so the redraw identity can be obtained from a reference coupling
even for the witness graph. -/
theorem erase_node
    (hq : q * q = q) (hb : Stable (fun s => D.mp s j) q hm)
    (hrel : Seeds.RelativeTo μ (mx.comap (oldAt z j)) (oldOthers z j)
      (m.comap (oldAt z j)))
    (ho : m.comap (oldAt z j) ≤ oldOthers z j)
    (hn : m.comap (newAt z j) ≤ bothOthers z j)
    (hr : MeasurePreserving r μ (D.marg j : Measure X))
    (hdraw : ∀ a : H (D.marg j : Measure X),
      Q (sup_le (both_le (j := j) hz.measurable) (new_mp hd hz j).measurable.comap_le)
        (pull hr a) = pull (new_mp hd hz j) (Q (factor_le (fun s => D.mp s j) q hm) a))
    (hpar : Measurable[m] parent) (hs : Measurable sample)
    (hk : Sampler (m := m) (D.marg j : Measure X) τ parent sample)
    (hu : Measurable[oldOthers z j] u) (hv : Measurable[bothOthers z j] v)
    (hF : Measurable F) {B : ℝ} (hB : ∀ a, ‖F a‖ ≤ B)
    (hstat : ∀ᵐ t ∂μ, F (u t, oldAt z j t) = F (v t, newAt z j t))
    (hredraw : ∀ᵐ t ∂μ, F (v t, newAt z j t) = F (v t, r t)) :
    sampledMean τ u (parent ∘ oldAt z j) sample F =ᵐ[μ]
      sampledMean τ v (parent ∘ newAt z j) sample F :=
  (data hd hz j).eliminate
    (fresh_of_relative (old_mp hd hz j) hm (old_le hz.measurable) hrel) hn hq
    (fun s t => funext fun a => D.comp s t j a) hb hr hdraw hpar ho hs hk hu hv hF hB
    hstat hredraw

end Szemeredi.Moments.Grid
