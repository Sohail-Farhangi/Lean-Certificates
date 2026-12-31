module

public import PMix.CollisionKernel

/-! # Offset diffuseness recurs at arbitrarily large scales -/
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

open PMix.Isolation
variable {κ : Kernel X X} [IsMarkovKernel κ]

theorem offset_mass (hg : Measurable g) (hp : Measurable p) (r : ℝ) :
    Measurable fun x ↦ Isolation.mass (A.sampled g p κ x) (A.Frame (g x)).dy r := by
  let M := A.canopy (hg.comp (measurable_fst (β := X)))
  have hm := M.watch (hp.comp (measurable_snd (α := X)))
  exact measurable_mass (Y := fun x ↦ (A.Frame (g x)).Pair)
    (F := fun x ↦ (A.Frame (g x)).dy) (p := fun x ↦ A.sample (g x) p)
    (fun x ↦ (A.Frame (g x)).mdy) (fun x ↦ A.msample (g x) hp)
    (hm.snd.snd.sub hm.fst.snd) r

variable {μ : Measure X} [IsFiniteMeasure μ] {S : X → X}

theorem offset_returns (hS : MeasurePreserving S μ μ)
    (hg : Measurable g) (hp : Measurable p) {b : ℝ} (hb : 0 < b) :
    ∀ᵐ x ∂μ, A.Joining (g x) (A.sampled g p κ x) →
      (¬ ∀ᵐ z ∂A.sampled g p κ x, z.1 = z.2) →
      ∃ r > 0, ∃ᶠ j in atTop, Isolation.mass (A.sampled g p κ (S^[j] x))
        (A.Frame (g (S^[j] x))).dy r < b := by
  have hv (i : ℕ) := visit hS (measurableSet_lt
    (A.offset_mass (κ := κ) hg hp (1 / ((i:ℝ)+1))) (measurable_const (a := b)))
  filter_upwards [ae_all_iff.mpr hv] with x hx
  intro J hn
  have hprob := J.prob
  have ha (c : ℝ) : ∀ᵐ z ∂A.sampled g p κ x, (A.Frame (g x)).dy z ≠ c :=
    J.no_offsets hn (countable_singleton c)
  obtain ⟨i,hi⟩ := sparse (A.Frame (g x)).mdy ha hb
  exact ⟨1 / ((i:ℝ)+1),by positivity,hx i hi⟩

end Admitted
end PMix.Reversal.Atlas
