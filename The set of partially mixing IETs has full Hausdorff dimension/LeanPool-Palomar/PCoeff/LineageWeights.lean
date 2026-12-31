module

public import PCoeff.LineageCounts
public import PCoeff.FabricEngine
public import PMix.MaskNow
public import PMix.LevelChange
public import PMix.LevelOscill

/-! # Masked level sums and normalized phase records -/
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


structure Mask (f : Graph → ℝ) : Prop where
  meas : Measurable f
  bound : ∀ p, |f p| ≤ 1

structure Masks (J : ProbabilityMeasure Graph) (b : ℕ → ℕ) (F : ℕ → Graph → ℝ)
    (f : Graph → ℝ) : Prop where
  now : ∀ j, Mask (F j)
  thenMask : Mask f
  off : ∀ p : Graph, p.1 = p.2 → f p = 0
  approach : ∀ᵐ p ∂(J : Measure Graph), Weak.Approaches (F ∘ b) f p

def weighted (U : Atlas n) (ω : ℕ → Fin U.m) (j : ℕ) (f : Graph → ℝ)
    (p : Book (n+2) × Graph) (q : ℚ) : ℂ :=
  p.1 (crossNow U ω q j p.2.1) * conj (p.1 (crossNow U ω q j p.2.2)) *
    f (march U ω q j p.2)

include A in
theorem weighted_meas (h : Mask f) (j : ℕ) (q : ℚ) :
    Measurable (fun p ↦ weighted U ω j f p q) := by
  have ht := A.translate_meas q j
  have hm : Measurable (crossNow U ω q j) := A.mtallyNow _ _
  exact ((mread measurable_fst (hm.comp measurable_snd.fst)).mul
    (Complex.continuous_conj.measurable.comp (mread measurable_fst
      (hm.comp measurable_snd.snd)))).mul
      (Complex.continuous_ofReal.measurable.comp (h.meas.comp
        ((ht.prodMap ht).comp measurable_snd)))

theorem weighted_bound (h : Mask f) (j : ℕ) {z : Book (n+2)} (hz : Tuned z)
    (p : Graph) (q : ℚ) : ‖weighted U ω j f (z,p) q‖ ≤ 1 := by
  simp only [weighted,norm_mul,RCLike.norm_conj,Complex.norm_real,hz.unit,one_mul,
    Real.norm_eq_abs]
  exact h.bound _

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


def gapY (p : Graph) := p.2.2-p.1.2
def levelDiff (U : Atlas n) (ω : ℕ → Fin U.m) (j : ℕ) (p : Graph) :=
  U.scaleAt ω j * gapY p

include A in
theorem unscale (j : ℕ) (c : Count (n+2)) :
    U.scaleAt ω j * coord (U.rAt ω j) c = coord (U.roofAt ω j) c := by
  change U.scaleAt ω j * (∑ i, c i • ((U.scaleAt ω j)⁻¹ * U.roofAt ω j i)) =
    ∑ i, c i • U.roofAt ω j i
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [mul_smul_comm,mul_inv_cancel_left₀ (A.scale_pos j).ne']

include A in
theorem level_change (j : ℕ) (r : ℝ) {p : Graph}
    (h₁ : p.1 ∈ domain U.ch.row (U.wAt ω j) (U.rAt ω j))
    (h₂ : p.2 ∈ domain U.ch.row (U.wAt ω j) (U.rAt ω j)) :
    levelDiff U ω j (march U ω r j p) = levelDiff U ω j p +
      (coord (U.roofAt ω j) (crossNow U ω r j p.1) -
       coord (U.roofAt ω j) (crossNow U ω r j p.2)) := by
  rw [← A.unscale,← A.unscale,crossNow,A.tallyNow_spec _ h₁,A.tallyNow_spec _ h₂]
  change U.scaleAt ω j * ((actualFlow U ω j (delay U ω r j) p.2).2 -
    (actualFlow U ω j (delay U ω r j) p.1).2) = _
  unfold levelDiff gapY
  ring

include A in
theorem phase_change (j : ℕ) (r : ℚ) (t : ℝ) {p : Graph}
    (h₁ : p.1 ∈ domain U.ch.row (U.wAt ω j) (U.rAt ω j))
    (h₂ : p.2 ∈ domain U.ch.row (U.wAt ω j) (U.rAt ω j)) :
    phase (t*levelDiff U ω j p) * weighted U ω j f (record (U.roofAt ω j) t,p) r =
    phase (t*levelDiff U ω j (march U ω r j p)) * f (march U ω r j p) := by
  simp only [weighted,record,A.level_change _ _ h₁ h₂,mul_add,mul_neg,sub_eq_add_neg,
    phase_add,Sampling.phase_conj,mul_assoc]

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


def oscill (U : Atlas n) (ω : ℕ → Fin U.m) (j k : ℕ) (f : Graph → ℝ) (t : ℝ) :=
  ∫ p, phase (t * levelDiff U ω j p) * f p ∂(seen U ω j k : Measure Graph)

theorem phase_level_cont (j : ℕ) :
    Continuous (fun x : ℝ × Graph ↦ phase (x.1 * levelDiff U ω j x.2)) := by
  unfold phase levelDiff gapY
  fun_prop

theorem oscill_meas (j k : ℕ) (h : Mask f) : Measurable (oscill U ω j k f) :=
  (((phase_level_cont (U := U) (ω := ω) j).measurable.mul
    (Complex.continuous_ofReal.measurable.comp (h.meas.comp measurable_snd))).stronglyMeasurable.integral_prod_right'
      (ν := (seen U ω j k : Measure Graph))).measurable

theorem oscill_bound (j k : ℕ) (h : Mask f) (t : ℝ) : ‖oscill U ω j k f t‖ ≤ 1 := by
  unfold oscill
  refine (norm_integral_le_of_norm_le_const (C := 1) ?_).trans ?_
  · exact .of_forall fun p ↦ by
      rw [norm_mul,norm_phase,one_mul,Complex.norm_real,Real.norm_eq_abs]
      exact h.bound p
  simp

include A in
theorem seen_valid (j k : ℕ) :
    ∀ᵐ p ∂(seen U ω j k : Measure Graph), p.1 ∈ domain U.ch.row (U.wAt ω j) (U.rAt ω j) ∧
      p.2 ∈ domain U.ch.row (U.wAt ω j) (U.rAt ω j) := by
  have ht : ∀ᵐ p ∂(panel U ω j : Measure Plane), p ∈ domain U.ch.row (U.wAt ω j) (U.rAt ω j) := by
    rw [A.panel_eq]
    exact ae_restrict_mem (domain_meas U.ch.row _ _)
  have hf : MeasurePreserving Prod.fst (seen U ω j k : Measure Graph) (panel U ω j : Measure Plane) :=
    ⟨measurable_fst,congrArg ProbabilityMeasure.toMeasure (A.seen_marginals j k).1⟩
  have hg : MeasurePreserving Prod.snd (seen U ω j k : Measure Graph) (panel U ω j : Measure Plane) :=
    ⟨measurable_snd,congrArg ProbabilityMeasure.toMeasure (A.seen_marginals j k).2⟩
  exact (hf.quasiMeasurePreserving.ae ht).and (hg.quasiMeasurePreserving.ae ht)

include A in
theorem oscill_shift (j k : ℕ) (h : Mask f) (t : ℝ) (r : ℚ) :
    (∫ p, phase (t*levelDiff U ω j p) * weighted U ω j f (record (U.roofAt ω j) t,p) r
      ∂(seen U ω j k : Measure Graph)) = oscill U ω j k f t := by
  have hm := A.march_preserves j k r
  have hs := ((phase_level_cont (U := U) (ω := ω) j).measurable.comp
    (measurable_const (a := t) |>.prodMk (measurable_id (α := Graph)))).mul
      (Complex.continuous_ofReal.measurable.comp h.meas)
  have he := integral_map hm.measurable.aemeasurable
    (hs.aestronglyMeasurable (μ := (seen U ω j k : Measure Graph).map (march U ω r j)))
  rw [hm.map_eq] at he
  refine Eq.trans ?_ he.symm
  apply integral_congr_ae
  filter_upwards [A.seen_valid j k] with p hp using A.phase_change j r t hp.1 hp.2

end Admitted
end PMix.Lineage.Atlas
end
