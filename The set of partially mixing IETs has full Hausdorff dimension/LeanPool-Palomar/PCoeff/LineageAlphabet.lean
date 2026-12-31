module

public import PCoeff.LineageAverages
public import PCoeff.LineageRanks
public import PCoeff.LineageFactors
public import PMix.LevelAlphabet
public import PMix.LevelBound

/-! # Finite old-gap alphabet and grouped spectral bound -/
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



open PMix.Twist PMix.Sectors Period
open scoped Classical ComplexConjugate


open PMix.Twist.Hull
variable {J : ProbabilityMeasure Graph} {k : ℕ → ℕ} {f : Graph → ℝ} {F : ℕ → Graph → ℝ}

open PMix.Tower
variable {M : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure (Book (n+2))}

open PMix.Motion Stage
variable {j : ℕ} {i I K : Fin (n+2)} {r l : ℕ}


def alphabet {R₀ : Docket n} {x h : Row (n+2)} {σ : ℝ} (V : Stage R₀ x h σ) : Finset ℤ :=
  Finset.univ.image (fun y : V.Floors × V.Floors ↦ (y.2.2.val : ℤ) - (y.1.2.val : ℤ))

def oldGap (U : Atlas n) (ω : ℕ → Fin U.m) (j k : ℕ) :=
  levelDiff U ω j ∘ observe U ω j k

include A in
theorem oldGap_meas (j k : ℕ) : Measurable (oldGap U ω j k) :=
  measurable_const.mul ((A.obs_mp j k).measurable.snd.snd.sub
    (A.obs_mp j k).measurable.fst.snd)

theorem oldGap_eq {k : ℕ}
    (hr : r < A.chain.clock j I) (hl : l < A.chain.clock j K)
    (h₁ : p.1 ∈ (U.stage ω j).floorSet I r)
    (h₂ : (climb U.docket (U.parameter ω) k p.1) ∈ (U.stage ω j).floorSet K l)
    (hz : p.2 ∈ Ico (0:ℝ) 1) :
    oldGap U ω j k p = (l:ℝ)-r := by
  have a := (U.stage ω j).scan_floor (p := p) (U.normalized ω) (A.scale_pos j)
    hr h₁ hz
  have b := (U.stage ω j).scan_floor (p := toss U.docket (U.parameter ω) k p)
    (U.normalized ω) (A.scale_pos j) hl h₂ hz
  unfold oldGap
  simp only [Function.comp_apply,levelDiff,gapY,observe,mul_sub]
  change U.scaleAt ω j * ((U.stage ω j).scan (toss U.docket (U.parameter ω) k p)).2 -
    U.scaleAt ω j * ((U.stage ω j).scan p).2 = _
  exact (congrArg₂ (· - ·) b.2 a.2).trans (add_sub_add_right_eq_sub _ _ _)

include A in
theorem oldGap_mem (j k : ℕ) (hp : p ∈ squareUnit) :
    ∃ d ∈ alphabet (U.stage ω j), oldGap U ω j k p = d := by
  let V := U.stage ω j
  have hx := U.normalized ω
  obtain ⟨i,r,hr,hi⟩ := V.located hx hp
  obtain ⟨a,l,hl,ha⟩ := V.located hx (toss_into (R₀:=U.docket) hx k hp)
  refine ⟨(l:ℤ)-r,Finset.mem_image.mpr ⟨(⟨i,r,hr⟩,⟨a,l,hl⟩),Finset.mem_univ _,rfl⟩,?_⟩
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  exact A.oldGap_eq (I := i) (K := a) hr hl hi ha hp.2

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



open PMix.Twist PMix.Sectors Period
open scoped Classical ComplexConjugate


open PMix.Twist.Hull
variable {J : ProbabilityMeasure Graph} {k : ℕ → ℕ} {f : Graph → ℝ} {F : ℕ → Graph → ℝ}

open PMix.Tower
variable {M : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure (Book (n+2))}

open PMix.Motion Stage
variable {j : ℕ} {i I K : Fin (n+2)} {r l : ℕ}


def readWeight (U : Atlas n) (ω : ℕ → Fin U.m) (j k : ℕ) (f : Graph → ℝ) :=
  f ∘ observe U ω j k

include A in
theorem readWeight_int (j k : ℕ) (hf : Mask f) :
    Integrable (readWeight U ω j k f) (μ.prod μ) := by
  apply Integrable.of_bound (hf.meas.comp (A.obs_mp j k).measurable).aestronglyMeasurable 1
  exact .of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hf.bound _

include A in
theorem oscill_old (j k : ℕ) (hf : Mask f) (t : ℝ) :
    oscill U ω j k f t =
      ∫ p, phase (t * oldGap U ω j k p) * readWeight U ω j k f p ∂μ.prod μ := by
  have hp := A.obs_mp j k
  have hm : Measurable (fun p ↦ phase (t * levelDiff U ω j p) * f p) :=
    ((phase_level_cont (U := U) (ω := ω) j).measurable.comp
      (measurable_const.prodMk measurable_id)).mul (Complex.continuous_ofReal.measurable.comp hf.meas)
  rw [oscill,← hp.map_eq,integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable]
  rfl

abbrev pullRep (U : Atlas n) (ω : ℕ → Fin U.m) := rep U.docket.π (U.docket.norm (U.normalized ω))

def energy (U : Atlas n) (ω : ℕ → Fin U.m) (j k : ℕ) (f : Graph → ℝ)
    (E : Set ℝ) :=
  4 * ∫ t, ‖oscill U ω j k f t‖ ∂(law (pullRep U ω) (event E)).restrict (Ioo 0 1)

include A in
theorem old_bound (j k : ℕ) (hf : Mask f) (E : Set ℝ) (v : V) (hv : ‖v‖ ≤ 1)
    (a : ℤ) (G : Plane → ℝ) (he : ∀ p ∈ squareUnit, ∀ d : ℤ, oldGap U ω j k p = d →
      readWeight U ω j k f p ≠ 0 → (G p : ℂ) = matrixEntry (pullRep U ω) v (event E) (a+d)) :
    (∫ p, readWeight U ω j k f p * G p ∂μ.prod μ)^2 ≤ energy U ω j k f E :=
  grouped_bound (pullRep U ω) (A.readWeight_int j k hf) (A.oldGap_meas j k)
    (square_full.mono fun _ hp ↦ A.oldGap_mem j k hp) v _ hv a G
    (square_full.mono he) _ (A.oscill_old j k hf) (oscill_bound j k hf)

end Admitted
end PMix.Lineage.Atlas
end
