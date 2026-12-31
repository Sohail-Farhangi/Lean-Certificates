module

public import PMix.WeakPush
public import PMix.SeenBoth

/-! # Graphs of varying maps over converging base laws -/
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
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}



def pairWith {X Y : Type*} (f : X → Y) (x : X) := (x, f x)

theorem graph_vary {M : ℕ → ProbabilityMeasure Plane} {m : ProbabilityMeasure Plane}
    {N : ℕ → ProbabilityMeasure Graph} {f : ℕ → Plane → Plane} {g : Plane → Plane}
    (hl : Tendsto M atTop (𝓝 m))
    (hp : ∀ j, MeasurePreserving (pairWith (f j)) (M j) (N j)) (hg : Measurable g)
    (ha : ∀ᵐ p ∂(m : Measure Plane), Weak.Approaches f g p) :
    Tendsto N atTop (𝓝 (m.map (pairWith g))) := by
  have hf : MeasurePreserving (pairWith g) m (m.map (pairWith g)) :=
    ⟨measurable_id.prodMk hg,rfl⟩
  refine Weak.push (f := fun j ↦ pairWith (f j)) (g := pairWith g) hl hp hf ?_
  filter_upwards [ha] with p h
  apply Weak.by_seq
  intro a ha z hz
  exact hz.prodMk_nhds (h.comp (ha.prodMk hz))

end Admitted
end PMix.Reversal.Atlas
