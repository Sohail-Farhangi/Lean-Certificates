module
public import Szemeredi.ArrayRealBits

/-!
# Recording a family of moving binary strings

The inclusion of the bits of an observation in a list is independent
of any choice of ultrafilter. A continuous readout of the strings
recovers the joint distribution in the limit.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Szemeredi.Seeds

variable {I Ω U J : Type*} [m₀ : MeasurableSpace Ω]

theorem Lists.readout_tendsto (L : Lists I Ω) {Y : Type*}
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (ν : ProbabilityMeasure Ω) (p : Ultrafilter I)
    {g : L.Space → Y} (hg : Continuous g) {h : I → Ω → Y}
    (hh : ∀ s x, g (L.encode s x) = h s x) :
    Tendsto (fun s => ν.map (h s)) (p : Filter I) (𝓝 ((L.law ν p).map g)) := by
  apply (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (L.law_tendsto ν p) hg).congr'
  refine Eventually.of_forall fun s => ProbabilityMeasure.toMeasure_injective ?_
  have he : g ∘ L.encode s = h s := funext (hh s)
  simp only [ProbabilityMeasure.toMeasure_map, Measure.map_map hg.measurable (L.measurable_encode s), he]

namespace RealBits

structure Strings (I Ω J : Type*) [MeasurableSpace Ω] where
  value : I → Ω → J → ℕ → Bool
  meas : ∀ j s, Measurable (fun x => value s x j)

namespace Strings

variable (R : Strings I Ω J) (L : Lists I Ω) {μ : ProbabilityMeasure Ω} (S : Faces (μ : Measure Ω) U)

def bit (a : J × ℕ) : Obs I Ω :=
  ⟨fun s => {x | R.value s x a.1 a.2 = true},
    fun s => ((measurable_pi_apply a.2).comp (R.meas a.1 s)) (measurableSet_singleton true)⟩

def present : Prop := range R.bit ⊆ L.tests

def read (z : L.Space) (j : J) (i : ℕ) := L.coord (R.bit (j,i)) z

theorem continuous_read : Continuous (R.read L) :=
  continuous_pi fun _ => continuous_pi fun _ => L.continuous_coord _

theorem bit_local {j : J} {u : U}
    (hf : ∀ s, Measurable[S.field u] (fun x => R.value s x j)) (n : ℕ) :
    R.bit (j,n) ∈ S.observations u :=
  fun s => ((measurable_pi_apply n).comp (hf s)) (measurableSet_singleton true)

theorem read_local (hr : R.present L) {j : J} {u : U}
    (hf : ∀ s, Measurable[S.field u] (fun x => R.value s x j)) :
    Measurable[L.node S u] (fun z => R.read L z j) := by
  let _ := L.node S u
  apply Measurable.of_eval
  intro n
  apply measurable_to_bool
  exact Table.event_meas L.coord (G := L.tests ∩ S.observations u) (i := R.bit (j,n))
    ⟨hr (mem_range_self _), R.bit_local S hf n⟩

theorem read_encode (hr : R.present L) (s : I) (x : Ω) :
    R.read L (L.encode s x) = R.value s x := by
  funext j n
  change L.coord (R.bit (j,n)) (L.encode s x) = _
  rw [show L.coord (R.bit (j,n)) (L.encode s x) = readBit s (R.bit (j,n)) x from
    congrFun (L.coord_encode (hr (mem_range_self (j,n))) s) x]
  apply Bool.eq_iff_iff.mpr
  exact @decide_eq_true_iff (x ∈ (R.bit (j,n)).val s) (Classical.propDecidable _)

theorem law [Countable J] (hr : R.present L) (ν : ProbabilityMeasure Ω) (p : Ultrafilter I) :
    Tendsto (fun s => ν.map (R.value s)) (p : Filter I) (𝓝 ((L.law ν p).map (R.read L))) :=
  L.readout_tendsto ν p (R.continuous_read L) (R.read_encode L hr)

end Strings
end RealBits
end Szemeredi.Seeds
