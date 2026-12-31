module

public import PCoeff.LineageSeats
public import PMix.StripIntegrals
public import PMix.StripMean
public import PMix.StripArea

/-! # Mean identities and area lower bounds on strips -/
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


variable {m a s : ℕ} {R : Finset ℕ} {d : ℤ} {E : Set ℝ} {q : Plane}

namespace UniformStrip
variable {A} (h : A.UniformStrip j m I K R f)


def bill (U : Atlas n) (ω : ℕ → Fin U.m) (j m : ℕ)
    (f : Graph → ℝ) (g : ℤ → ℝ) (p : Plane) :=
  readWeight U ω j m f p * g ⌊oldGap U ω j m p⌋

include h

theorem mbill (g : ℤ → ℝ) : Measurable (bill U ω j m f g) :=
  (h.bounded.meas.comp (A.obs_mp j m).measurable).mul
    ((measurable_of_countable g).comp (A.oldGap_meas j m).floor)

theorem int_bill (g : ℤ → ℝ) (hg : ∀ d, |g d| ≤ 1) :
    Integrable (bill U ω j m f g) (μ.prod μ) := by
  refine Integrable.of_bound (h.mbill g).aestronglyMeasurable 1 (.of_forall fun p ↦ ?_)
  rw [bill,Real.norm_eq_abs,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hg _)).trans (h.bounded.bound _)

theorem mportion (g : ℤ → ℝ) (hr : r ∈ R) : Measurable (portion U ω j m I f g r) :=
  Measurable.ite (((U.stage ω j).floor_meas (h.inside _ hr)).preimage measurable_fst)
    (h.mbill g) measurable_const

theorem int_portion (g : ℤ → ℝ) (hg : ∀ d, |g d| ≤ 1) (hr : r ∈ R) :
    Integrable (portion U ω j m I f g r) (μ.prod μ) := by
  refine (h.int_bill g hg).mono (h.mportion g hr).aestronglyMeasurable ?_
  refine .of_forall fun p ↦ ?_
  unfold portion
  split
  · exact le_rfl
  rw [norm_zero]
  exact norm_nonneg _

theorem int_up (hr : r ∈ R) (hl : a+r ∈ R) (g : ℤ → ℝ) :
    (∫ p, portion U ω j m I f g (a+r) p ∂μ.prod μ) =
      ∫ p, portion U ω j m I f g r p ∂μ.prod μ := by
  have ht := toss_mp (R₀:=U.docket) (U.normalized ω) a
  conv_lhs => rw [← ht.map_eq,integral_map ht.measurable.aemeasurable
    (h.mportion g hl).aestronglyMeasurable]
  exact integral_congr_ae (square_full.mono fun _ hp ↦ h.portion_up hr hl hp g)

theorem int_same (hr : r ∈ R) (hl : l ∈ R) (g : ℤ → ℝ) :
    (∫ p, portion U ω j m I f g l p ∂μ.prod μ) =
      ∫ p, portion U ω j m I f g r p ∂μ.prod μ := by
  rcases le_total r l with he|he
  · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le' he
    exact h.int_up hr hl g
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le' he
  exact (h.int_up hl hr g).symm

end UniformStrip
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


variable {m a s : ℕ} {R : Finset ℕ} {d : ℤ} {E : Set ℝ} {q : Plane}

namespace UniformStrip
variable {A} (h : A.UniformStrip j m I K R f)


include h

theorem portion_sum (g : ℕ → ℤ → ℝ) (G : Plane → ℝ)
    (he : ∀ p ∈ squareUnit, ∀ r ∈ R, ∀ d, A.Seated j m I K r d p → G p = g r d) :
    (∫ p, readWeight U ω j m f p * G p ∂μ.prod μ) =
      ∫ p, ∑ r ∈ R, portion U ω j m I f (g r) r p ∂μ.prod μ := by
  apply integral_congr_ae
  filter_upwards [square_full] with p hp
  by_cases hz : readWeight U ω j m f p = 0
  · simp [portion,hz]
  obtain ⟨r,hr,d,hc,_⟩ := h.support p hp hz
  rw [Finset.sum_eq_single_of_mem r hr,portion,ite_eq_left hc.left,
    he p hp r hr d hc,hc.diff hp,Int.floor_intCast]
  intro l hl hne
  have hh : p.1 ∉ (U.stage ω j).floorSet I l := fun hm ↦ hne (hc.unique (h.inside _ hl) hm).symm
  rw [portion,ite_eq_right hh]

theorem portion_identity (hr : r ∈ R) (g : ℤ → ℝ) (hg : ∀ d, |g d| ≤ 1) :
    (∫ p, bill U ω j m f g p ∂μ.prod μ) =
      (R.card:ℝ) * ∫ p, portion U ω j m I f g r p ∂μ.prod μ := by
  have he := h.portion_sum (fun _ ↦ g) (fun p ↦ g ⌊oldGap U ω j m p⌋)
    (fun p hp _ _ d hc ↦ by rw [hc.diff hp,Int.floor_intCast])
  refine he.trans ?_
  rw [integral_finsetSum _ (fun i hi ↦ h.int_portion g hg hi)]
  exact (Finset.sum_congr rfl (fun i hi ↦ h.int_same hr hi g)).trans
    (by rw [Finset.sum_const,nsmul_eq_mul])

theorem average (g : ℕ → ℤ → ℝ) (hg : ∀ r d, |g r d| ≤ 1)
    (G : Plane → ℝ)
    (he : ∀ p ∈ squareUnit, ∀ r ∈ R, ∀ d, A.Seated j m I K r d p → G p = g r d) :
    (∫ p, readWeight U ω j m f p * (∑ r ∈ R, g r ⌊oldGap U ω j m p⌋) ∂μ.prod μ) =
      (R.card:ℝ) * ∫ p, readWeight U ω j m f p * G p ∂μ.prod μ := by
  rw [h.portion_sum g G he,integral_finsetSum _ (fun i hi ↦ h.int_portion _ (hg i) hi),
    Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  change (∫ p, ∑ i ∈ R, bill U ω j m f (g i) p ∂μ.prod μ) = _
  rw [integral_finsetSum _ (fun i _ ↦ h.int_bill _ (hg i))]
  exact Finset.sum_congr rfl fun i hi ↦ h.portion_identity hi _ (hg i)

end UniformStrip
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

open PMix.Lineage.Strip
variable {m s a : ℕ} {α β : ℝ} {R : Finset ℕ} {E : Set ℝ} {d : ℤ}


include A in
theorem strip_area (ha : 0 ≤ α) (hb : α < β) :
    ∃ c > 0, ∀ᶠ j in atTop, c ≤
      (U.stage ω (j+1)).width 0 * ((levels (U.scaleAt ω j) α β).card:ℝ) := by
  have hd : 0 < D.B := lt_of_lt_of_le (by norm_num) D.two
  have hl : 0 < (β-α)/2 := half_pos (sub_pos.mpr hb)
  have hσ := U.ch.small
  refine ⟨(β-α)/2 * (U.ch.eps / D.B),mul_pos hl (div_pos hσ hd),?_⟩
  filter_upwards [(A.scale_top.const_mul_atTop (sub_pos.mpr hb)).eventually
    (eventually_ge_atTop 2)] with j hj
  have hc : U.ch.eps / D.B ≤ U.scaleAt ω j * (U.stage ω (j+1)).width 0 :=
    A.chain.copy_scale j 0
  apply (mul_le_mul_of_nonneg_left hc hl.le).trans
  rw [← mul_assoc,mul_comm]
  exact mul_le_mul_of_nonneg_left (many_levels (A.scale_pos j) ha hj)
    ((U.stage ω _).positive _).le

theorem less_roof : (r:ℝ)/U.scaleAt ω j < U.rAt ω j I ↔ r < A.chain.clock j I := by
  change (r:ℝ)/U.scaleAt ω j < (U.scaleAt ω j)⁻¹ * U.roofAt ω j I ↔ _
  rw [div_eq_inv_mul,mul_lt_mul_iff_right₀ (inv_pos.mpr (A.scale_pos j)),
    ← Nat.cast_lt (α := ℝ) (m := r) (n := A.chain.clock j I),A.chain.clock_eq]
  rfl

theorem strip_inside (h : β < u.val.1.2 I) (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val)) :
    ∀ᶠ j in atTop, ∀ r ∈ levels (U.scaleAt ω (b j)) α β, r < A.chain.clock (b j) I := by
  filter_upwards [(tendsto_pi_nhds.mp hb.fst_nhds.snd_nhds I).eventually (lt_mem_nhds h)]
    with j hj
  intro r hr
  exact A.less_roof.mp (((levels_iff (A.scale_pos _)).mp hr).2.trans hj)

end Admitted
end PMix.Lineage.Atlas
end
