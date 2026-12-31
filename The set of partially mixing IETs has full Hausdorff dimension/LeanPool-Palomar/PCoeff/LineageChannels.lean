module

public import PCoeff.LineageFloors
public import PMix.FloorDiffuse
public import PMix.FloorCondition
public import PMix.FloorChannels

/-! # Countably many diffuse spectral channels -/
@[expose] public section
noncomputable section

section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter
open scoped Classical
namespace PMix.Lineage.Chain

variable {n : ℕ} {R₀ : Docket n} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain R₀ x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



theorem no_interior_atom (ha : a < P.clock p I) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    (P.floorLaw p I a) {t} = 0 := by
  obtain ⟨c,C,hc,_,hg⟩ := P.floor_grid ha
  have hb := D.two
  have hd := D.frac
  let ε := min t (1-t)
  have he : 0 < ε := lt_min ht.1 (sub_pos.mpr ht.2)
  apply hg.singleton (Lineage.separated P.regular he p) D.rad (by positivity) hc (by positivity)
  change |t| ∈ Set.Icc ε (1-ε)
  rw [abs_of_pos ht.1]
  exact ⟨min_le_left _ _, le_sub_comm.mpr (min_le_right _ _)⟩

theorem cont_part (ha : a < P.clock p I) :
    NullSingletonClass ((P.floorLaw p I a).restrict (Set.Ioo 0 1)) := by
  constructor
  intro t
  rw [Measure.restrict_apply (measurableSet_singleton _)]
  by_cases ht : t ∈ Set.Ioo (0:ℝ) 1
  · exact measure_mono_null Set.inter_subset_left (P.no_interior_atom ha ht)
  have he : {t} ∩ Set.Ioo (0:ℝ) 1 = ∅ := Set.eq_empty_iff_forall_notMem.mpr
    (by rintro _ ⟨rfl,hh⟩; exact ht hh)
  rw [he,measure_empty]

theorem floor_diffuse (ha : a < P.clock p I) :
    Cascade.Diffuse ((P.floorLaw p I a).restrict (Set.Ioo 0 1)) (height A h ω) := by
  let := P.cont_part ha
  obtain ⟨c,C,hc,hC,hg⟩ := P.floor_grid ha
  exact Lineage.diffuse P.regular (hg.mono Measure.restrict_le_self) hc hC
    ((P.floor_support p I a).filter_mono (ae_mono Measure.restrict_le_self))

end PMix.Lineage.Chain
end

section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter PMix.Cascade
open scoped Classical
namespace PMix.Lineage.Chain

variable {n : ℕ} {R₀ : Docket n} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain R₀ x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



variable {l : ℕ}


open Set PMix.Cascade
open scoped ENNReal Topology


variable {ν : Measure ℝ} [IsFiniteMeasure ν]

def standardize (h : ν Set.univ ≠ 0) : ProbabilityMeasure ℝ :=
  ⟨(ν Set.univ)⁻¹ • ν, ⟨by
    rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel h (measure_ne_top _ _)]⟩⟩

theorem standardize_diffuse {d : ℕ} {H : ℕ → Row d}
    (hd : Diffuse ν H) (h : ν Set.univ ≠ 0) :
    Diffuse (standardize h) H := by
  intro b hb
  let u := (ν Set.univ)⁻¹
  have hu : 0 < u.toReal := ENNReal.toReal_pos
    (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)) (ENNReal.inv_ne_top.mpr h)
  obtain ⟨τ,hτ,ha⟩ := hd (b/(u.toReal*u.toReal)) (by positivity)
  refine ⟨τ,hτ,?_⟩
  filter_upwards [ha] with N hN
  change ((u • ν).prod (u • ν)).real _ < b
  rw [Measure.prod_smul_left,Measure.prod_smul_right,measureReal_def,
    Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,
    ENNReal.toReal_mul,ENNReal.toReal_mul,← mul_assoc,mul_comm]
  exact (lt_div_iff₀ (by positivity : 0 < u.toReal*u.toReal)).mp hN

theorem standardize_integral (h : ν Set.univ ≠ 0) (g : ℝ → ℝ) :
    (∫ t, g t ∂ν) = ν.real Set.univ * (∫ t, g t ∂(standardize h : Measure ℝ)) := by
  change _ = _ * (∫ t, g t ∂((ν Set.univ)⁻¹ • ν))
  rw [integral_smul_measure,smul_eq_mul,measureReal_def,← mul_assoc,← ENNReal.toReal_mul,
    ENNReal.mul_inv_cancel h (measure_ne_top _ _),ENNReal.toReal_one,one_mul]

end PMix.Lineage.Chain
end

section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter PMix.Cascade
open scoped Classical
namespace PMix.Lineage.Chain

variable {n : ℕ} {R₀ : Docket n} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain R₀ x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



variable {l : ℕ}


open Set PMix.Cascade
open scoped ENNReal Topology


def interiorLaw (p : ℕ) (I : Fin (n+2)) (a : ℕ) :=
  (P.floorLaw p I a).restrict (Set.Ioo 0 1)

instance interior_finite (p : ℕ) (I : Fin (n+2)) (a : ℕ) :
    IsFiniteMeasure (P.interiorLaw p I a) := by unfold interiorLaw; infer_instance

abbrev Channel := { i : ℕ × Fin (n+2) × ℕ //
  i.2.2 < P.clock i.1 i.2.1 ∧ P.interiorLaw i.1 i.2.1 i.2.2 Set.univ ≠ 0 }

def channels (i : P.Channel) : ProbabilityMeasure ℝ := standardize i.property.2

theorem channels_diffuse (i : P.Channel) :
    Diffuse (P.channels i) (height A h ω) :=
  standardize_diffuse (P.floor_diffuse i.property.1) i.property.2

theorem channels_limit {g : ℕ → ℝ → ℝ} (ha : a < P.clock p I)
    (hl : ∀ i, Tendsto (fun j ↦ ∫ t, g j t ∂(P.channels i : Measure ℝ)) atTop (𝓝 0)) :
    Tendsto (fun j ↦ ∫ t, g j t ∂P.interiorLaw p I a) atTop (𝓝 0) := by
  by_cases h : P.interiorLaw p I a Set.univ = 0
  · have he : P.interiorLaw p I a = 0 := Measure.measure_univ_eq_zero.mp h
    simp only [he,integral_zero_measure]
    exact tendsto_const_nhds
  let i : P.Channel := ⟨(p,I,a),ha,h⟩
  have ht := (hl i).const_mul ((P.interiorLaw p I a).real Set.univ)
  rw [mul_zero] at ht
  exact ht.congr fun j ↦ (standardize_integral h (g j)).symm

end PMix.Lineage.Chain
end
