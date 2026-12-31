module

public import PMix.BundlePair
public import PMix.SlideMarginal
public import PMix.ComponentDecomposition

/-! # Planar samples read on the parameter of a component -/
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

def canopy (hg : Measurable g) : Figure.Canopy X (n+1) where
  w x := (g x).val.1.1
  r x := (g x).val.1.2
  gear x := A.layout (g x)
  mw := hg.subtype_coe.fst.fst
  mr := hg.subtype_coe.fst.snd

def sample (u : U.states ω) (p : X → Graph) (x : X) := (A.Frame u).decode (p x)

theorem msample (u : U.states ω) (hp : Measurable p) : Measurable (A.sample u p) :=
  (A.Frame u).mdecode.comp hp

def sampled (g : X → U.states ω) (p : X → Graph) (κ : X → Measure X) (x : X) :=
  (κ x).map (A.sample (g x) p)

variable {κ : Kernel X X} [IsMarkovKernel κ]

theorem sampled_prob (hp : Measurable p) (x : X) :
    IsProbabilityMeasure (A.sampled g p κ x) := by
  constructor
  rw [sampled,Measure.map_apply (A.msample _ hp) MeasurableSet.univ,preimage_univ,measure_univ]

theorem sampled_event (hp : Measurable p)
    {E : ∀ x : X, Set (A.Frame (g x)).Pair} (he : ∀ x, MeasurableSet (E x))
    (hm : MeasurableSet {z : X × X | A.sample (g z.1) p z.2 ∈ E z.1}) :
    Measurable (fun x ↦ (A.sampled g p κ x).real (E x)) := by
  have hh (x : X) : (A.sampled g p κ x).real (E x) =
      (κ x (Prod.mk x ⁻¹' {z : X × X | A.sample (g z.1) p z.2 ∈ E z.1})).toReal := by
    rw [measureReal_def,sampled,Measure.map_apply (A.msample _ hp) (he x)]
    rfl
  simp only [hh]
  exact (Kernel.measurable_kernel_prodMk_left hm).ennreal_toReal

end Admitted
end PMix.Reversal.Atlas
