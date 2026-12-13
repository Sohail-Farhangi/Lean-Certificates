module

public import Szemeredi.CapArea
public import Szemeredi.WAP

/-!
# Exact measure-preserving density of the spherical-cap example

For the upper bound we average over possible cap centres. Any invariant
law on the hereditary hull admits a dominating mean. Its restriction
along the orbit of the north pole gives a probability measure on the
sphere. Fubini for that probability and normalized surface area replaces
the finite approximation to a Haar average.
-/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
namespace Szemeredi.Cap
open Szemeredi.Amenable

local instance wordCountable : Countable F := inferInstanceAs (Countable (Quot _))

theorem compatible (c : ℝ) : Compatible act (cap c) (B c) := by
  intro x D hD
  let W := ⋂ g ∈ D, act g ⁻¹' cap c
  have ho : IsOpen W := isOpen_biInter_finset fun g _ => (cap_open c).preimage (act_cont g)
  have hx : x ∈ W := mem_iInter₂.mpr hD
  obtain ⟨_,hy,g,rfl⟩ := mem_closure_iff.mp (dense_orbit x) W ho hx
  refine ⟨g,fun s hs => ?_⟩
  change act (s*g) north ∈ cap c
  rw [act_mul]
  exact mem_iInter₂.mp hy s hs

theorem area_le_dmp (c : ℝ) : sigma.real (cap c) ≤ dmp (B c) :=
  name_bound sigma act act_one act_mul act_preserved (cap_open c).measurableSet (compatible c)

/-- A continuous function equal to one for heights above c and vanishing
at heights at most b, where b < c. -/
def kernel (b c : ℝ) (x y : S) :=
  min 1 (max 0 ((dot x.val y.val - b) / (c-b)))

theorem kernel_cont (b c : ℝ) (x : S) : Continuous (kernel b c x) := by
  unfold kernel dot
  fun_prop

theorem kernel_symm (b c : ℝ) (x y : S) : kernel b c x y = kernel b c y x := by
  unfold kernel
  rw [dot_symm]

theorem kernel_nonneg (b c : ℝ) (x y : S) : 0 ≤ kernel b c x y :=
  le_min zero_le_one (le_max_left _ _)

theorem kernel_le (b c : ℝ) (x y : S) : kernel b c x y ≤ 1 := min_le_left _ _

theorem kernel_bound (b c : ℝ) (x y : S) : ‖kernel b c x y‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (kernel_nonneg _ _ _ _)]
  exact kernel_le _ _ _ _

theorem kernel_one {b c : ℝ} (h : b < c) (g : F) (x : S) (hx : act g⁻¹ x ∈ cap c) :
    kernel b c (act g north) x = 1 := by
  change c < height (act g⁻¹ x) at hx
  rw [act_height,inv_inv] at hx
  refine min_eq_left (le_max_of_le_right ?_)
  rw [le_div_iff₀ (sub_pos.mpr h),one_mul]
  exact sub_le_sub hx.le le_rfl

theorem kernel_zero {b c : ℝ} (h : b < c) (g : F) (x : S) (hx : act g⁻¹ x ∉ cap b) :
    kernel b c (act g north) x = 0 := by
  change ¬ b < height (act g⁻¹ x) at hx
  rw [act_height,inv_inv] at hx
  unfold kernel
  rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt hx))
    (sub_pos.mpr h).le),min_eq_right zero_le_one]

theorem average_cont (b c : ℝ) (ν : Measure S) [IsProbabilityMeasure ν] :
    Continuous (fun x => ∫ y, kernel b c x y ∂ν) :=
  continuous_of_dominated (F := kernel b c)
    (fun x => (kernel_cont b c x).aestronglyMeasurable)
    (fun x => Eventually.of_forall (kernel_bound b c x)) (integrable_const 1)
    (Eventually.of_forall fun y => by
      simp only [kernel_symm b c _ y]
      exact kernel_cont b c y)

theorem average_le {b c : ℝ} (h : b < c) (x : S) :
    (∫ y, kernel b c x y ∂sigma) ≤ sigma.real (cap b) := by
  apply dense_orbit.induction_on
    (p := fun z => (∫ y, kernel b c z y ∂sigma) ≤ sigma.real (cap b)) x
    (isClosed_le (average_cont b c sigma) continuous_const)
  intro g
  have hm := (cap_open b).measurableSet
  have hv := hm.preimage (act_cont g⁻¹).measurable
  rw [← (act_preserved g⁻¹).measureReal_preimage hm.nullMeasurableSet,
    ← integral_indicator_one hv]
  apply integral_mono
    ((kernel_cont _ _ _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((integrable_const (1 : ℝ)).indicator hv)
  intro y
  by_cases hy : y ∈ act g⁻¹ ⁻¹' cap b
  · rw [indicator_of_mem hy]
    exact kernel_le _ _ _ _
  · rw [indicator_of_notMem hy,kernel_zero h g y hy]

theorem dmp_le_area {b c : ℝ} (h : b < c) : dmp (B c) ≤ sigma.real (cap b) := by
  let _ : TopologicalSpace F := ⊥
  let _ : DiscreteTopology F := ⟨rfl⟩
  let i (g : F) := act g north
  obtain ⟨q,hq⟩ := dominating_mean (B c)
  obtain ⟨ν,hν⟩ := realize q i
  have hF := average_cont b c (ν : Measure S)
  have hlow (x : S) : dmp (B c) ≤ ∫ y, kernel b c x y ∂(ν : Measure S) := by
    apply dense_orbit.induction_on
      (p := fun z => dmp (B c) ≤ ∫ y, kernel b c z y ∂(ν : Measure S)) x
      (isClosed_le continuous_const hF)
    intro g
    rw [hν _ (kernel_cont _ _ _)]
    apply (hq g⁻¹).trans
    apply q.mono
    intro t
    change ind (B c) (g⁻¹*t) ≤ kernel b c (act g north) (act t north)
    by_cases ht : g⁻¹*t ∈ B c
    · have hx : act g⁻¹ (act t north) ∈ cap c := by rw [← act_mul]; exact ht
      rw [kernel_one h g _ hx]
      exact ind_le_one _ _
    · rw [ind_apply,indicator_of_notMem ht]
      exact kernel_nonneg _ _ _ _
  have hI : Integrable (Function.uncurry (kernel b c)) (sigma.prod (ν : Measure S)) := by
    have hcont : Continuous (Function.uncurry (kernel b c)) := by
      unfold Function.uncurry kernel dot
      fun_prop
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hl := integral_mono (μ := sigma) (integrable_const (dmp (B c)))
    (hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hlow
  rw [integral_integral_swap hI] at hl
  have hu := integral_mono (μ := (ν : Measure S))
    ((average_cont b c sigma).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (integrable_const (sigma.real (cap b))) (average_le h)
  have he : (fun y => ∫ x, kernel b c x y ∂sigma) = (fun y => ∫ x, kernel b c y x ∂sigma) := by
    funext y
    simp only [kernel_symm b c _ y]
  rw [he] at hl
  simpa only [integral_const,probReal_univ,one_smul] using hl.trans hu

theorem density {c : ℝ} (hc : -1 < c) (hc' : c < 1) :
    dmp (B c) = sigma.real (cap c) ∧ sigma.real (cap c) = (1-c)/2 := by
  refine ⟨le_antisymm ?_ (area_le_dmp c),cap_area hc hc'⟩
  rw [cap_area hc hc']
  by_contra! h
  have hmax : max (-1) (1-2*dmp (B c)) < c := max_lt hc (by linarith)
  obtain ⟨b,hb,hb'⟩ := exists_between hmax
  have hu := dmp_le_area hb'
  rw [cap_area (max_lt_iff.mp hb).1 (hb'.trans hc')] at hu
  linarith [(max_lt_iff.mp hb).2]

end Szemeredi.Cap
