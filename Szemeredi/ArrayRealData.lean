module
public import Szemeredi.ArrayRealStrings

/-!
# Moving bounded real observations on node fields

The bound can depend on the observation. The output is continuous
on the entire compact binary space, with the same individual bounds.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Szemeredi.Seeds.RealBits

structure Data (I Ω J : Type*) [MeasurableSpace Ω] where
  value : I → Ω → J → ℝ
  bound : J → ℝ
  nonneg : ∀ j, 0 ≤ bound j
  estimate : ∀ j s x, |value s x j| ≤ bound j
  meas : ∀ j s, Measurable (fun x => value s x j)

namespace Data

variable {I Ω U J : Type*} [m₀ : MeasurableSpace Ω] {μ : ProbabilityMeasure Ω}
    (P : Data I Ω J) (L : Lists I Ω) (S : Faces (μ : Measure Ω) U)

def codes : Strings I Ω J where
  value := fun s x j => encode (P.bound j) (P.value s x j)
  meas := fun j s => (measurable_encode _).comp (P.meas j s)

def read (z : L.Space) (j : J) := decode (P.bound j) (P.codes.read L z j)

theorem continuous_read : Continuous (P.read L) :=
  continuous_pi fun j => (continuous_decode _).comp
    ((continuous_apply j).comp (P.codes.continuous_read L))

theorem bound_read (z : L.Space) (j : J) : |P.read L z j| ≤ P.bound j :=
  abs_decode_le (P.nonneg j) _

theorem read_local (hr : P.codes.present L) {j : J} {u : U}
    (hf : ∀ s, Measurable[S.field u] (fun x => P.value s x j)) :
    Measurable[L.node S u] (fun z => P.read L z j) :=
  (continuous_decode _).measurable.comp
    (P.codes.read_local L S hr (j := j) fun s => (measurable_encode _).comp (hf s))

theorem read_encode (hr : P.codes.present L) (s : I) (x : Ω) :
    P.read L (L.encode s x) = P.value s x := by
  funext j
  rw [read,P.codes.read_encode L hr]
  exact decode_encode (P.estimate j s x)

theorem law [Countable J] (hr : P.codes.present L) (ν : ProbabilityMeasure Ω) (p : Ultrafilter I) :
    Tendsto (fun s => ν.map (P.value s)) (p : Filter I) (𝓝 ((L.law ν p).map (P.read L))) :=
  L.readout_tendsto ν p (P.continuous_read L) (P.read_encode L hr)

end Data
end Szemeredi.Seeds.RealBits
