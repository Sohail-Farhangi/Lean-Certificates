module

public import PCoeff.LineageUnique
public import PCoeff.CanopySample
public import PCoeff.FabricTrace
public import PMix.ReadSample
public import PMix.ReadTests
public import PMix.ReadProjected

/-! # Measurable samples and countable tests of recurrence -/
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
variable {g : X → U.states ω} {p : X → Graph}

def canopy (hg : Measurable g) : Canopy X (n+2) where
  row := U.ch.row
  m := U.ch.label
  w x := (g x).val.1.1
  z x := (A.X (g x)).z
  d _ := U.ch.eps
  g x := (A.Frame (g x)).g
  room x := (A.Frame (g x)).room
  mw := hg.subtype_coe.fst.fst
  mz := A.mz.comp hg

def sample (u : U.states ω) (p : X → Graph) (x : X) := (A.Frame u).snapBack (p x)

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
variable {g : X → U.states ω} {p : X → Graph}

variable {κ : Kernel X X} [IsMarkovKernel κ]

theorem sampled_tests (hg : Measurable g) (hp : Measurable p)
    (q : ℚ) (I : Finset ℕ) :
    Measurable fun x ↦ discrepancy (A.sampled g p κ x) (A.Frame (g x)).H.together
      (A.Frame (g x)).snapshot 1 q I := by
  let S := test Graph I
  have hS : MeasurableSet S := test_meas I
  let M := A.canopy (hg.comp (measurable_fst (β := X)))
  have hm : Measurable fun z : X × X ↦ p z.2 := hp.comp measurable_snd
  let E (x) := (A.Frame (g x)).snapshot ⁻¹' S
  have hE x : MeasurableSet (E x) := hS.preimage (A.Frame (g x)).snapshot_emb.measurable
  let F (x) := (A.Frame (g x)).H.together.move (1*q) ⁻¹' E x
  have hF x : MeasurableSet (F x) :=
    (hE x).preimage (((A.Frame (g x)).horizontal_meas _).prodMap
      ((A.Frame (g x)).horizontal_meas _))
  exact (A.sampled_event (g := g) (κ := κ) hp hF
    (hS.preimage (M.watch_across hm (1*q)))).sub
      (A.sampled_event (g := g) (κ := κ) hp hE (hS.preimage (M.watch hm)))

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
variable {g : X → U.states ω} {p : X → Graph}

variable {κ : Kernel X X} [IsMarkovKernel κ] {I : Type*} {T : I → X → X}
    {x : X}

def Covaries (g : X → U.states ω) (p : X → Graph) (κ : X → Measure X)
    (T : I → X → X) (x : X) (i : I) (t : ℝ) : Prop :=
  (A.Frame (g x)).V.together.move t ∘ A.sample (g x) p =ᵐ[κ x] A.sample (g x) p ∘ T i

theorem sampled_vertical (hp : Measurable p) (hm : ∀ i, MeasurePreserving (T i) (κ x) (κ x))
    (hq : ∀ q : ℚ, ∃ i, A.Covaries g p κ T x i q) (t : ℝ) :
    MeasurePreserving ((A.Frame (g x)).V.together.move t)
      (A.sampled g p κ x) (A.sampled g p κ x) := by
  have := A.sampled_prob (g := g) (κ := κ) hp x
  refine (A.Frame (g x)).pair_of_rat (fun q ↦ ?_) t
  obtain ⟨i,hi⟩ := hq q
  exact push_motion (hm i) (A.msample _ hp) (A.msample _ hp)
    ((A.Frame (g x)).both_meas q) hi

omit [IsMarkovKernel κ] in
theorem sampled_ergodic (hp : Measurable p) (he : ErgodicLaw T (κ x))
    (ht : ∀ i, ∃ t, A.Covaries g p κ T x i t) :
    (A.Frame (g x)).VErgodic (A.sampled g p κ x) :=
  push_ergodic (U := fun t ↦ ⇑((A.Frame (g x)).V.together.move t)) (A.msample _ hp) he ht

end Admitted
end PMix.Lineage.Atlas
end
