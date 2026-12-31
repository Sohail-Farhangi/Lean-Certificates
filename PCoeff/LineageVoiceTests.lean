module

public import PCoeff.LineageRejection
public import PCoeff.LineageChords
public import PCoeff.LineageSamples
public import PMix.MarkedVoice
public import PMix.MarkedDiff
public import PMix.MarkedTests
public import PMix.MarkedStream

/-! # Measurable marked trials and compatible streams -/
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

variable {X : Type*} [MeasurableSpace X] (A : U.Admitted ω D δ)

namespace Admitted
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}


open PMix.Twist PMix.Sectors
variable {g : X → U.states ω} {p : X → Graph} {κ : Kernel X X} [IsMarkovKernel κ]


theorem field_phase {z : X → Book (n+2)} (hg : Measurable g) (hz : Measurable z)
    (a : ∀ x, (A.Frame (g x)).Points) (hm : Measurable fun x ↦ (A.Frame (g x)).read (a x))
    (t : ℝ) : Measurable fun x ↦ (A.Frame (g x)).voice (z x) t (a x) := by
  let M := A.canopy hg
  apply mread hz
  exact first_joint (r:=M.r) (measurable_pi_iff.mpr M.heights) ((hm.snd.add measurable_const).sub
    (M.read_up a hm measurable_const).snd)
    (fun x ↦ ⟨_,(M.rows x).tally_spec t (a x)⟩)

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
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}


open PMix.Twist PMix.Sectors
variable {g : X → U.states ω} {p : X → Graph} {κ : Kernel X X} [IsMarkovKernel κ]


def trial (g : X → U.states ω) (p : X → Graph) (κ : Kernel X X) (j : ℕ) : Set (X × Book (n+2)) :=
  {a | ∀ q : ℚ, diff (A.sampled g p κ a.1) ((A.Frame (g a.1)).voice a.2 q) ≤ 1/((j:ℝ)+1)}

theorem trial_meas (hg : Measurable g) (hp : Measurable p) (j : ℕ) :
    MeasurableSet (A.trial g p κ j) := by
  rw [trial,ofPred_forall]
  exact MeasurableSet.iInter fun q ↦ measurableSet_le (A.measured_diff hg hp q) measurable_const

theorem trial_good (hp : Measurable p) {z : Book (n+2)} (hz : Tuned z) {j : ℕ} {x : X}
    (ht : (x,z) ∈ A.trial g p κ j) :
    Twist.Good (A.sampled g p κ x) ((A.Frame (g x)).voice z) (1/((j:ℝ)+1)) := by
  have := A.sampled_prob (g:=g) (κ:=κ) hp x
  exact (A.Frame (g x)).good_of_rat hz ht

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

variable {X : Type*} [MeasurableSpace X] (A : U.Admitted ω D δ)

namespace Admitted
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}


open PMix.Twist PMix.Sectors
variable {g : X → U.states ω} {p : X → Graph} {κ : Kernel X X} [IsMarkovKernel κ]


def evolve (g : X → U.states ω) (x : X) := U.advance (g x).val.2.2.1

theorem evolve_meas (hg : Measurable g) : Measurable (Function.uncurry (evolve g)) := by
  have hm : Measurable fun p : Fin U.m × Book (n+2) ↦ U.advance p.1 p.2 :=
    measurable_from_prod_countable_right (fun l ↦ (U.advance_cont l).measurable)
  exact hm.comp ((hg.subtype_coe.snd.snd.fst.comp measurable_fst).prodMk measurable_snd)

theorem quotient_meas : Measurable (fun v : Book (n+2) × Book (n+2) ↦ quotient v.1 v.2) :=
  Measurable.of_eval fun c ↦ ((measurable_pi_apply c).comp measurable_fst).mul
    (Complex.continuous_conj.measurable.comp ((measurable_pi_apply c).comp measurable_snd))

variable {R : X → X} {π : Kernel X (Book (n+2))} [IsMarkovKernel π]

structure Stream (g : X → U.states ω) (R : X → X) (π : Kernel X (Book (n+2))) : Prop where
  tuned : ∀ x, ∀ᵐ z ∂π x, Tuned z
  sings : ∀ x, ∀ᵐ z ∂π x, (A.Frame (g x)).Sings z
  diffuse : ∀ x, ExitNull (π x)
  push : ∀ x, MeasurePreserving (evolve g x) (π x) (π (R x))

end Admitted
end PMix.Lineage.Atlas
end
