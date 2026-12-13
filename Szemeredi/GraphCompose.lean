module
public import Szemeredi.GraphMotion

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # Composition of the reference and witness operators -/
attribute [local instance] Ultrafilter.semigroup
variable {M X : Type*} [Semigroup M] [MeasurableSpace X] [TopologicalSpace X]
    [BorelSpace X] [MetrizableSpace X] [SecondCountableTopology X] [CompactSpace X]
namespace Motion
variable {D : Motion M X} {ν ρ τ : ProbabilityMeasure X} {p q : Ultrafilter M}

theorem Proper.weak (h : D.Proper ν) (hp : D.Sends ν ρ p)
    {B : Set X} (hb : B ∈ D.family) (x : Hilb ν) :
    Tendsto (fun s => ⟪x,mark ν ((D.gen.meas hb).preimage (D.meas s))⟫) (p : Filter M)
      (𝓝 ⟪x,(h.join hp).op (mark ρ (D.gen.meas hb))⟫) := by
  refine all_generator.weak (c := 1) zero_lt_one (fun _ => mark_norm _ _)
    (((h.join hp).op_norm _).trans (mark_norm _ _)) ?_ x
  intro A ha
  refine (h.rectangle hp (all_generator.meas ha) hb).congr' ?_
  exact Eventually.of_forall fun i => (L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
    (all_generator.meas ha) ((D.gen.meas hb).preimage (D.meas i))).symm

theorem Proper.composition (hν : D.Proper ν) (hρ : D.Proper ρ)
    (hp : D.Sends ρ τ p) (hq : D.Sends ν ρ q) :
    (hν.join (hp.mul hq)).op = (hν.join hq).op.comp (hρ.join hp).op := by
  apply D.gen.ext
  intro B hb
  apply ext_inner_left ℝ
  intro x
  let V := (hν.join hq).op
  have ht := hρ.weak hp hb (ContinuousLinearMap.adjoint V x)
  have hi := iterated (p := p) (q := q)
    (f := fun t => ⟪x,mark ν ((D.gen.meas hb).preimage (D.meas t))⟫) (g := fun s =>
      ⟪ContinuousLinearMap.adjoint V x,mark ρ ((D.gen.meas hb).preimage (D.meas s))⟫)
    (by
      intro s
      rw [ContinuousLinearMap.adjoint_inner_left]
      refine (hν.weak hq (D.stable s B hb) x).congr' (Eventually.of_forall ?_)
      intro t
      have he : D.act t ⁻¹' (D.act s ⁻¹' B) = D.act (s*t) ⁻¹' B := by
        ext y
        simp only [mem_preimage,D.comp]
      congr 2) ht
  rw [ContinuousLinearMap.adjoint_inner_left] at hi
  exact tendsto_nhds_unique (hν.weak (hp.mul hq) hb x) hi

end Motion
end Szemeredi.Graph
