module
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # Integer characters separate closed subgroups of a torus

A continuous function invariant by the subgroup has no Fourier coefficient
outside its annihilator. Apply uniqueness to the difference of two translates
of the distance to the subgroup. Only a zero series is summed pointwise.
-/

@[expose] public section
noncomputable section
namespace NilBohr.Alweiss
open UnitAddTorus AddCircle MeasureTheory Metric Set
variable {N : ℕ}

private theorem mult_add (w : Fin N → ℤ) (z y : UnitAddTorus (Fin N)) :
    mFourier w (z+y) = mFourier w z * mFourier w y := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply, smul_add,
    toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

private theorem mult_one (w : Fin N → ℤ) (z : UnitAddTorus (Fin N)) :
    mFourier w z = 1 ↔ ∑ j, w j • z j = 0 := by
  have h (s : Finset (Fin N)) :
      ∏ j ∈ s, fourier (w j) (z j) = (toCircle (∑ j ∈ s, w j • z j) : ℂ) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, ih, Finset.sum_insert hi, toCircle_add,
        Circle.coe_mul, fourier_apply]
  change ∏ j, fourier (w j) (z j) = 1 ↔ _
  rw [h]
  refine ⟨fun hh => injective_toCircle one_ne_zero ?_, fun hh => by simp [hh]⟩
  exact Subtype.ext (by simpa using hh)

section
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem translation (f : UnitAddTorus (Fin N) → ℂ)
    (b : UnitAddTorus (Fin N)) (w : Fin N → ℤ) :
    mFourierCoeff f w =
      mFourier (-w) b * mFourierCoeff (fun z => f (b + z)) w := by
  unfold mFourierCoeff
  rw [← integral_add_left_eq_self (fun z => mFourier (-w) z • f z) b]
  simp only [mult_add, smul_eq_mul, mul_assoc, integral_const_mul]

private theorem subtract (f g : C(UnitAddTorus (Fin N), ℂ)) (w : Fin N → ℤ) :
    mFourierCoeff (f-g) w = mFourierCoeff f w - mFourierCoeff g w := by
  simp only [mFourierCoeff, ContinuousMap.sub_apply, smul_sub]
  exact integral_sub
    (((mFourier (-w)).continuous.smul f.continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _))
    (((mFourier (-w)).continuous.smul g.continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _))

end

theorem separate (H : AddSubgroup (Fin N → UnitAddCircle))
    (hc : IsClosed (H : Set (Fin N → UnitAddCircle))) (x : Fin N → UnitAddCircle)
    (hx : x ∉ H) :
    ∃ w : Fin N → ℤ, (∀ b ∈ H, ∑ j, w j • b j = 0) ∧ ∑ j, w j • x j ≠ 0 := by
  classical
  let f : C(UnitAddTorus (Fin N), ℂ) :=
    ⟨fun z => (infDist z (H : Set (Fin N → UnitAddCircle)) : ℂ),
      Complex.continuous_ofReal.comp (continuous_infDist_pt _)⟩
  let g : C(UnitAddTorus (Fin N), ℂ) :=
    ⟨fun z => f (x + z), f.continuous.comp (continuous_const.add continuous_id)⟩
  have hf (b : Fin N → UnitAddCircle) (hb : b ∈ H) :
      (fun z => f (b+z)) = f := by
    have he : (fun z => b + z) '' (H : Set (Fin N → UnitAddCircle)) = H := by
      ext z
      exact ⟨by rintro ⟨y,hy,rfl⟩; exact H.add_mem hb hy,
        fun hz => ⟨z-b,H.sub_mem hz hb,add_sub_cancel _ _⟩⟩
    funext z
    apply congrArg Complex.ofReal
    have h := infDist_image (x := z) (t := (H : Set (Fin N → UnitAddCircle)))
      (isometry_add_left b)
    rwa [he] at h
  by_contra! hn
  have hcoeff (w : Fin N → ℤ) : mFourierCoeff (f-g) w = 0 := by
    rw [subtract, sub_eq_zero]
    by_cases hw : ∀ b ∈ H, ∑ j, (-w) j • b j = 0
    · have he := translation f x w
      rw [(mult_one _ _).mpr (hn (-w) hw), one_mul] at he
      exact he
    push Not at hw
    obtain ⟨b,hb,hb'⟩ := hw
    have hm : mFourier (-w) b ≠ 1 := mt (mult_one _ _).mp hb'
    have vanish (a : UnitAddTorus (Fin N) → ℂ) (ha : (fun z => a (b + z)) = a) :
        mFourierCoeff a w = 0 := by
      have he := translation a b w
      rw [ha] at he
      by_contra hz
      exact hm (mul_right_cancel₀ hz (he.symm.trans (one_mul _).symm))
    rw [vanish _ (hf b hb), vanish g ?_]
    funext z
    change f (x + (b + z)) = f (x + z)
    rw [add_left_comm]
    exact congrFun (hf b hb) (x+z)

  have hs : Summable (mFourierCoeff (f-g)) := by
    rw [show mFourierCoeff (f-g) = 0 from funext hcoeff]
    exact summable_zero
  have hts := hasSum_mFourier_series_apply_of_summable (f := f-g) hs 0
  simp only [hcoeff, zero_smul, ContinuousMap.sub_apply] at hts
  have ht := sub_eq_zero.mp (hts.unique hasSum_zero)
  change f 0 = f (x + 0) at ht
  rw [add_zero] at ht
  apply hx
  apply (hc.mem_iff_infDist_zero ⟨0,H.zero_mem⟩).mpr
  exact (Complex.ofReal_injective ht.symm).trans (infDist_zero_of_mem H.zero_mem)

end NilBohr.Alweiss
