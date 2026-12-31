module

public import PMix.MarkedVoice

/-! # Measurable expected discrepancy of the sampled component -/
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


open PMix.Twist PMix.Sectors
variable {g : X → U.states ω} {p : X → Graph} {κ : Kernel X X} [IsMarkovKernel κ]


theorem measured_diff (hg : Measurable g) (hp : Measurable p) (t : ℝ) :
    Measurable (fun a : X × Book (n+2) ↦ diff (A.sampled g p κ a.1)
      ((A.Frame (g a.1)).voice a.2 t)) := by
  let Z := X × Book (n+2)
  let f (u : Z × X) :=
    let C := A.Frame (g u.1.1)
    let a := A.sample (g u.1.1) p u.2
    ‖C.voice u.1.2 t a.1-C.voice u.1.2 t a.2‖
  have hm : Measurable fun u : Z × X ↦ g u.1.1 := hg.comp measurable_fst.fst
  have hz : Measurable fun u : Z × X ↦ u.1.2 := measurable_fst.snd
  have hh := (A.canopy hm).watch (hp.comp (measurable_snd (α:=Z)))
  have hf : Measurable f :=
    ((A.field_phase hm hz (fun u ↦ (A.sample (g u.1.1) p u.2).1) hh.fst t).sub
      (A.field_phase hm hz (fun u ↦ (A.sample (g u.1.1) p u.2).2) hh.snd t)).norm
  have h₀ : Measurable (fun a : Z ↦ ∫ y, f (a,y) ∂κ a.1) :=
    (hf.stronglyMeasurable.integral_kernel_prod_right' (κ:=κ.comap Prod.fst measurable_fst)).measurable
  convert h₀ using 1
  ext1 a
  have h₁ := (A.Frame (g a.1)).mvoice a.2 t
  exact integral_map (A.msample _ hp).aemeasurable
    (((h₁.comp measurable_fst).sub (h₁.comp measurable_snd)).norm.aestronglyMeasurable)

end Admitted
end PMix.Reversal.Atlas
