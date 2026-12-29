module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.GelfandDuality
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Finset.Preimage
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Dynamics.Ergodic.Action.OfMinimal
public import Mathlib.Dynamics.Ergodic.Function
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Topology.Algebra.PontryaginDual
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.UrysohnsLemma
public import Mixing.FMZAveraging
public import Mixing.FMZRepresentations
public import Mixing.FMZSystems

@[expose] public section

/-! ## Mixing.TwoLevelIntegralTower -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/






/-! # Integral towers with one optional upper level -/

section

open MeasureTheory Filter Set
open scoped ENNReal Classical

namespace Mixing

variable {X : Type*} [MeasurableSpace X]

def towerBottom (x : X) : X × Bool := (x, false)
def towerTop (x : X) : X × Bool := (x, true)

/-- The unnormalized measure of the two-level tower, with an upper level over `B`.
The unused upper-level points have measure zero. -/
noncomputable def twoLevelTowerRawMeasure (μ : Measure X) (B : Set X) : Measure (X × Bool) :=
  μ.map (fun x ↦ (x, false)) + (μ.restrict B).map (fun x ↦ (x, true))

/-- The measure of the tower divided by its total mass. -/
noncomputable def twoLevelTowerMeasure (μ : Measure X) (B : Set X) : Measure (X × Bool) :=
  (1 + μ B)⁻¹ • twoLevelTowerRawMeasure μ B

instance (μ : Measure X) [IsProbabilityMeasure μ] (B : Set X) :
    IsProbabilityMeasure (twoLevelTowerMeasure μ B) := by
  have hbot : Measurable (towerBottom : X → X × Bool) := measurable_id.prodMk measurable_const
  have htop : Measurable (towerTop : X → X × Bool) := measurable_id.prodMk measurable_const
  have htotal : twoLevelTowerRawMeasure μ B univ = 1 + μ B := by
    change (μ.map towerBottom + (μ.restrict B).map towerTop) univ = _
    rw [Measure.add_apply, Measure.map_apply hbot MeasurableSet.univ, Measure.map_apply htop MeasurableSet.univ,
      preimage_univ, preimage_univ, measure_univ, Measure.restrict_apply_univ]
  refine ⟨?_⟩
  rw [twoLevelTowerMeasure, Measure.smul_apply, smul_eq_mul, htotal]
  exact ENNReal.inv_mul_cancel (by simp) (ENNReal.add_ne_top.mpr ⟨by simp, measure_ne_top _ _⟩)

/-- The normalized tower measure is concentrated on the two allowed levels. -/
theorem ae_twoLevelTower_supported (μ : Measure X) (B : Set X) (hB : MeasurableSet B) :
    ∀ᵐ w ∂twoLevelTowerMeasure μ B, w.2 = false ∨ w.1 ∈ B := by
  let A : Set (X × Bool) := {w | w.2 = true ∧ w.1 ∉ B}
  have hA : MeasurableSet A :=
    (measurableSet_eq_fun measurable_snd measurable_const).inter (measurable_fst hB).compl
  have he : {w : X × Bool | ¬ (w.2 = false ∨ w.1 ∈ B)} = A := by
    ext w
    rcases w with ⟨x, b⟩
    cases b <;> simp [A]
  have hbot : Measurable (towerBottom : X → X × Bool) := measurable_id.prodMk measurable_const
  have htop : Measurable (towerTop : X → X × Bool) := measurable_id.prodMk measurable_const
  have hpre₀ : towerBottom ⁻¹' A = ∅ := by ext x; simp [towerBottom, A]
  have hpre₁ : towerTop ⁻¹' A = Bᶜ := by ext x; simp [towerTop, A]
  rw [ae_iff, he, twoLevelTowerMeasure, Measure.smul_apply, smul_eq_mul]
  change _ * (μ.map towerBottom + (μ.restrict B).map towerTop) A = 0
  rw [Measure.add_apply, Measure.map_apply hbot hA, Measure.map_apply htop hA, hpre₀, hpre₁,
    measure_empty, Measure.restrict_apply hB.compl]
  simp

noncomputable def towerNext (e : X ≃ᵐ X) (B : Set X) (x : X × Bool) : X × Bool :=
  if x.2 = true then
    if x.1 ∈ B then towerBottom (e x.1) else x
  else if x.1 ∈ B then towerTop x.1 else towerBottom (e x.1)

noncomputable def towerPrevious (e : X ≃ᵐ X) (B : Set X) (x : X × Bool) : X × Bool :=
  if x.2 = true then
    if x.1 ∈ B then towerBottom x.1 else x
  else if e.symm x.1 ∈ B then towerTop (e.symm x.1) else towerBottom (e.symm x.1)

/-- The integral automorphism with return time two on `B` and one elsewhere. -/
noncomputable def twoLevelTowerEquiv (e : X ≃ᵐ X) (B : Set X) (hB : MeasurableSet B) :
    (X × Bool) ≃ᵐ (X × Bool) where
  toFun := towerNext e B
  invFun := towerPrevious e B
  left_inv := by
    rintro ⟨x, b⟩
    cases b <;> by_cases hx : x ∈ B <;>
      simp [towerNext, towerPrevious, towerBottom, towerTop, hx]
  right_inv := by
    rintro ⟨x, b⟩
    cases b
    · by_cases hx : e.symm x ∈ B <;>
        simp [towerNext, towerPrevious, towerBottom, towerTop, hx]
    · by_cases hx : x ∈ B <;>
        simp [towerNext, towerPrevious, towerBottom, towerTop, hx]
  measurable_toFun := by
    change Measurable (towerNext e B)
    have hm : MeasurableSet {x : X × Bool | x.1 ∈ B} := measurable_fst hB
    have hb : MeasurableSet {x : X × Bool | x.2 = true} :=
      measurableSet_eq_fun measurable_snd measurable_const
    have h0 : Measurable (towerBottom : X → X × Bool) := measurable_id.prodMk measurable_const
    have h1 : Measurable (towerTop : X → X × Bool) := measurable_id.prodMk measurable_const
    have hf : Measurable (fun w : X × Bool ↦ towerBottom (e w.1)) :=
      h0.comp (e.measurable.comp measurable_fst)
    exact (hf.ite hm measurable_id).ite hb ((h1.comp measurable_fst).ite hm hf)
  measurable_invFun := by
    change Measurable (towerPrevious e B)
    have hm : MeasurableSet {x : X × Bool | x.1 ∈ B} := measurable_fst hB
    have hi : MeasurableSet {x : X × Bool | e.symm x.1 ∈ B} := (e.symm.measurable.comp measurable_fst) hB
    have hb : MeasurableSet {x : X × Bool | x.2 = true} :=
      measurableSet_eq_fun measurable_snd measurable_const
    have h0 : Measurable (towerBottom : X → X × Bool) := measurable_id.prodMk measurable_const
    have h1 : Measurable (towerTop : X → X × Bool) := measurable_id.prodMk measurable_const
    have he : Measurable (fun w : X × Bool ↦ e.symm w.1) := e.symm.measurable.comp measurable_fst
    exact ((h0.comp measurable_fst).ite hm measurable_id).ite hb ((h1.comp he).ite hi (h0.comp he))

theorem twoLevelTowerEquiv_measurePreserving (e : X ≃ᵐ X) {μ : Measure X}
    (he : MeasurePreserving e μ μ) (B : Set X) (hB : MeasurableSet B) :
    MeasurePreserving (twoLevelTowerEquiv e B hB) (twoLevelTowerMeasure μ B)
      (twoLevelTowerMeasure μ B) := by
  let F := twoLevelTowerEquiv e B hB
  have hF := F.measurable
  have hbot : Measurable (towerBottom : X → X × Bool) := measurable_id.prodMk measurable_const
  have htop : Measurable (towerTop : X → X × Bool) := measurable_id.prodMk measurable_const
  have hb₁ : Measure.map (F ∘ towerBottom) (μ.restrict B) = Measure.map towerTop (μ.restrict B) := by
    apply Measure.map_congr
    filter_upwards [ae_restrict_mem hB] with x hx
    change towerNext e B (towerBottom x) = _
    simp [towerNext, towerBottom, hx]
  have hb₀ : Measure.map (F ∘ towerBottom) (μ.restrict Bᶜ) =
      Measure.map (towerBottom ∘ e) (μ.restrict Bᶜ) := by
    apply Measure.map_congr
    filter_upwards [ae_restrict_mem hB.compl] with x hx
    change towerNext e B (towerBottom x) = _
    simp [towerNext, towerBottom, show x ∉ B from hx]
  have ht : Measure.map (F ∘ towerTop) (μ.restrict B) =
      Measure.map (towerBottom ∘ e) (μ.restrict B) := by
    apply Measure.map_congr
    filter_upwards [ae_restrict_mem hB] with x hx
    change towerNext e B (towerTop x) = _
    simp [towerNext, towerTop, hx]
  have heμ : Measure.map (towerBottom ∘ e) μ = Measure.map towerBottom μ := by
    rw [← Measure.map_map hbot e.measurable, he.map_eq]
  have hsplit : Measure.map (F ∘ towerBottom) μ = Measure.map towerTop (μ.restrict B) +
      Measure.map (towerBottom ∘ e) (μ.restrict Bᶜ) := by
    conv_lhs => rw [← Measure.restrict_add_restrict_compl (μ := μ) hB]
    rw [Measure.map_add _ _ (hF.comp hbot), hb₁, hb₀]
  refine ⟨hF, ?_⟩
  change Measure.map F (twoLevelTowerMeasure μ B) = _
  rw [twoLevelTowerMeasure, Measure.map_smul _ hF.aemeasurable]
  congr 1
  change Measure.map F (Measure.map towerBottom μ + Measure.map towerTop (μ.restrict B)) = _
  rw [Measure.map_add _ _ hF, Measure.map_map hF hbot, Measure.map_map hF htop, hsplit, ht]
  calc
    _ = (μ.restrict B + μ.restrict Bᶜ).map (towerBottom ∘ e) + (μ.restrict B).map towerTop := by
      rw [Measure.map_add _ _ (hbot.comp e.measurable)]
      ac_rfl
    _ = _ := by rw [Measure.restrict_add_restrict_compl hB, heμ]; rfl

theorem measurePreserving_perm_zpow (e : X ≃ᵐ X) {μ : Measure X}
    (he : MeasurePreserving e μ μ) (n : ℤ) :
    MeasurePreserving (((e.toEquiv : Equiv.Perm X) ^ n : Equiv.Perm X) : X → X) μ μ := by
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Equiv.Perm.coe_pow]
    exact he.iterate n
  | negSucc n =>
    have hn : (Int.negSucc n : ℤ) = -((n + 1 : ℕ) : ℤ) := by omega
    rw [hn, zpow_neg, zpow_natCast, ← inv_pow, Equiv.Perm.coe_pow]
    exact (he.symm e).iterate _

/-- The probability-preserving integer action of the two-level integral tower. -/
noncomputable def twoLevelTowerSystem (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (he : MeasurePreserving e μ μ) (B : Set X) (hB : MeasurableSet B) :
    System (Multiplicative ℤ) (X × Bool) where
  measure := twoLevelTowerMeasure μ B
  probability := inferInstance
  act g := (((twoLevelTowerEquiv e B hB).toEquiv ^ g.toAdd : Equiv.Perm (X × Bool)) : _ → _)
  act_one := by funext x; change ((twoLevelTowerEquiv e B hB).toEquiv ^ (0 : ℤ)) x = x; simp
  act_mul g h := by
    funext x
    let F := (twoLevelTowerEquiv e B hB).toEquiv
    change (F ^ (g.toAdd + h.toAdd)) x = (F ^ g.toAdd) ((F ^ h.toAdd) x)
    rw [zpow_add]
    rfl
  preserves g := measurePreserving_perm_zpow _ (twoLevelTowerEquiv_measurePreserving e he B hB) g.toAdd

end Mixing
end

/-! ## Mixing.ChaconTower -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/






/-!
# The classical Chacon tower over the ternary odometer

This is the height-one integral tower description in §2.2 of Janvresse, Prikhod’ko,
de la Rue and Ryzhikov, "Weak limits of powers of Chacon's automorphism"
(arXiv:1301.2904). The height is two over the spacer cylinders and one elsewhere.
-/

section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Topology Classical

namespace Mixing

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- The additive group of 3-adic integers, underlying the ternary odometer. -/
abbrev ChaconOdometer := ℤ_[3]

noncomputable instance : MeasurableSpace ChaconOdometer := borel ChaconOdometer
instance : BorelSpace ChaconOdometer := ⟨rfl⟩

/-- Haar probability of the ternary odometer, normalized on the whole compact group. -/
noncomputable def chaconOdometerMeasure : Measure ChaconOdometer :=
  addHaarMeasure ⟨⟨univ, isCompact_univ⟩, by simp⟩

instance : IsProbabilityMeasure chaconOdometerMeasure :=
  ⟨addHaarMeasure_self (K₀ := ⟨⟨univ, isCompact_univ⟩, by simp⟩)⟩

instance : IsAddHaarMeasure chaconOdometerMeasure := by
  unfold chaconOdometerMeasure
  infer_instance

/-- In particular the exceptional odometer point with all digits equal to two has measure zero. -/
theorem chaconOdometerMeasure_singleton (x : ChaconOdometer) :
    chaconOdometerMeasure {x} = 0 := by
  let A (n : ℕ) : Set ChaconOdometer := {(n : ChaconOdometer)}
  have hm (n : ℕ) : MeasurableSet (A n) := measurableSet_singleton _
  have hDisj : Pairwise (fun i j ↦ _root_.Disjoint (A i) (A j)) := by
    intro i j hij
    exact Set.disjoint_singleton.mpr fun he ↦ hij (Nat.cast_injective he)
  have hMeasure (n : ℕ) : chaconOdometerMeasure (A n) = chaconOdometerMeasure {x} :=
    (addHaar_singleton chaconOdometerMeasure (n : ChaconOdometer)).trans
      (addHaar_singleton chaconOdometerMeasure x).symm
  by_contra hn
  have he : chaconOdometerMeasure (⋃ n, A n) = ⊤ := by
    rw [measure_iUnion hDisj hm]
    simp_rw [hMeasure]
    exact ENNReal.tsum_const_eq_top_of_ne_zero hn
  exact (measure_ne_top _ _) he

instance : NullSingletonClass chaconOdometerMeasure := ⟨chaconOdometerMeasure_singleton⟩

/-- The ordinary integers in the odometer, including the exceptional orbit, form a null set. -/
theorem chaconOdometer_integerPoints_null :
    chaconOdometerMeasure (Set.range (fun n : ℤ ↦ (n : ChaconOdometer))) = 0 :=
  (Set.countable_range _).measure_zero _

/-- Adding one on the ternary odometer. -/
noncomputable def chaconOdometerStep : ChaconOdometer ≃ᵐ ChaconOdometer :=
  (Homeomorph.addRight (1 : ChaconOdometer)).toMeasurableEquiv

theorem chaconOdometerStep_preserving :
    MeasurePreserving chaconOdometerStep chaconOdometerMeasure chaconOdometerMeasure := by
  change MeasurePreserving (fun x : ChaconOdometer ↦ x + 1) chaconOdometerMeasure chaconOdometerMeasure
  simpa only [add_comm (_ : ChaconOdometer) 1] using
    measurePreserving_add_left chaconOdometerMeasure 1

/-- The additional level occurs when the first ternary digit, starting from the
least significant end, which is different from two is one. The congruence can
equivalently be imposed on `x + 1` at the first nonzero position. -/
noncomputable def chaconSpacer : Set ChaconOdometer :=
  ⋃ n : ℕ, {x | ‖x + 1 - (2 : ChaconOdometer) * (3 : ChaconOdometer) ^ n‖ ≤
    ((3 : ℕ) : ℝ) ^ (-(n + 1 : ℕ) : ℤ)}

theorem chaconSpacer_measurable : MeasurableSet chaconSpacer := by
  apply MeasurableSet.iUnion
  intro n
  exact measurableSet_le (by fun_prop) measurable_const

/-- The exact ternary-cylinder criterion for the spacer. For example, at
index `n = 0` it requires `x ≡ 1 (mod 3)`. -/
theorem mem_chaconSpacer_iff_modular (x : ChaconOdometer) :
    x ∈ chaconSpacer ↔ ∃ n : ℕ, PadicInt.toZModPow (n + 1) (x + 1) =
      (2 : ZMod (3 ^ (n + 1))) * (3 : ZMod (3 ^ (n + 1))) ^ n := by
  simp only [chaconSpacer, mem_iUnion, mem_ofPred_eq]
  refine exists_congr fun n ↦ ?_
  rw [PadicInt.norm_le_pow_iff_mem_span_pow (p := 3) _ (n + 1),
    ← PadicInt.ker_toZModPow (p := 3) (n + 1),
    RingHom.mem_ker, map_sub, sub_eq_zero, map_mul, map_pow, map_ofNat, map_ofNat]

/-- The probability-preserving Chacon tower system from the ternary odometer.
It uses counting measure on the allowed levels and Haar probability on the
odometer base, followed by a common normalization. -/
noncomputable def chaconTowerSystem : System (Multiplicative ℤ) (ChaconOdometer × Bool) :=
  twoLevelTowerSystem chaconOdometerStep chaconOdometerMeasure chaconOdometerStep_preserving
    chaconSpacer chaconSpacer_measurable

/-- The first step of the Chacon tower goes up precisely over a spacer cylinder. -/
theorem chaconTower_bottom_step (x : ChaconOdometer) :
    chaconTowerSystem.act (Multiplicative.ofAdd 1) (x, false) =
      if x ∈ chaconSpacer then (x, true) else (x + 1, false) := by
  classical
  change ((twoLevelTowerEquiv chaconOdometerStep chaconSpacer chaconSpacer_measurable).toEquiv ^
    (1 : ℤ)) (x, false) = _
  rw [zpow_one]
  change towerNext chaconOdometerStep chaconSpacer (x, false) = _
  simp [towerNext, towerTop, towerBottom, chaconOdometerStep]

/-- The step from an occupied upper level returns to the base at the odometer successor. -/
theorem chaconTower_top_step (x : ChaconOdometer) (hx : x ∈ chaconSpacer) :
    chaconTowerSystem.act (Multiplicative.ofAdd 1) (x, true) = (x + 1, false) := by
  change ((twoLevelTowerEquiv chaconOdometerStep chaconSpacer chaconSpacer_measurable).toEquiv ^
    (1 : ℤ)) (x, true) = _
  rw [zpow_one]
  change towerNext chaconOdometerStep chaconSpacer (x, true) = _
  simp [towerNext, towerBottom, chaconOdometerStep, hx]

end Mixing
end

/-! ## Mixing.ChaconOdometerErgodic -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/






/-! # Ergodicity and rigidity of the ternary odometer -/

section

open MeasureTheory MeasureTheory.Measure Filter
open scoped ENNReal Topology

namespace Mixing

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

instance : chaconOdometerMeasure.Regular := by
  unfold chaconOdometerMeasure
  infer_instance

/-- The Haar-preserving adding machine is ergodic by density of the integers in
the additive group of 3-adic integers. -/
theorem chaconOdometerStep_ergodic : Ergodic chaconOdometerStep chaconOdometerMeasure := by
  have hd : DenseRange (fun n : ℤ ↦ n • (1 : ChaconOdometer)) := by
    simpa only [zsmul_one] using (PadicInt.denseRange_intCast (p := 3))
  change Ergodic (fun x : ChaconOdometer ↦ x + 1) chaconOdometerMeasure
  simpa only [add_comm (_ : ChaconOdometer) 1] using
    ergodic_add_left_of_denseRange_zsmul hd chaconOdometerMeasure

/-- Haar translation on the ternary odometer. -/
theorem chaconOdometer_translate_preserving (a : ChaconOdometer) :
    MeasurePreserving (fun x : ChaconOdometer ↦ x + a) chaconOdometerMeasure chaconOdometerMeasure := by
  simpa only [add_comm (_ : ChaconOdometer) a] using measurePreserving_add_left chaconOdometerMeasure a

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- As translations tend to zero, the associated operators converge strongly on
the finite-exponent complex Lp spaces of the odometer. -/
theorem tendsto_chaconOdometer_translate_Lp_general {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (v : Lp ℂ p chaconOdometerMeasure) :
    Tendsto (fun a : ChaconOdometer ↦
      Lp.compMeasurePreserving (fun x ↦ x + a) (chaconOdometer_translate_preserving a) v)
      (𝓝 0) (𝓝 v) := by
  let Q : C(ChaconOdometer × ChaconOdometer, ChaconOdometer) :=
    ⟨fun w ↦ w.2 + w.1, continuous_snd.add continuous_fst⟩
  have hQ : Tendsto Q.curry (𝓝 0) (𝓝 (Q.curry 0)) := Q.curry.continuous.tendsto _
  have hv : Tendsto (fun _ : ChaconOdometer ↦ v) (𝓝 0) (𝓝 v) := tendsto_const_nhds
  have h := hv.compMeasurePreservingLp hQ chaconOdometer_translate_preserving
    (chaconOdometer_translate_preserving 0) hp
  have hz : (Q.curry 0 : ChaconOdometer → ChaconOdometer) = id := by
    funext x
    exact add_zero x
  rw [show Lp.compMeasurePreserving (Q.curry 0) (chaconOdometer_translate_preserving 0) v = v from
    Lp.ext (by
      refine (Lp.coeFn_compMeasurePreserving v (chaconOdometer_translate_preserving 0)).trans
        (.of_forall fun x ↦ ?_)
      exact congrArg v (congrFun hz x))] at h
  exact h

/-- As translations tend to zero, the associated operators converge strongly on
the odometer's complex L² space. -/
theorem tendsto_chaconOdometer_translate_Lp (v : Lp ℂ 2 chaconOdometerMeasure) :
    Tendsto (fun a : ChaconOdometer ↦
      Lp.compMeasurePreserving (fun x ↦ x + a) (chaconOdometer_translate_preserving a) v)
      (𝓝 0) (𝓝 v) := tendsto_chaconOdometer_translate_Lp_general (by norm_num) v

/-- The displacements used in the complete odometer cycles tend to zero. -/
theorem tendsto_chaconOdometer_pow_three :
    Tendsto (fun n : ℕ ↦ (3 : ChaconOdometer)^n) atTop (𝓝 0) := by
  apply tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mpr
  change ‖((3 : ℕ) : ChaconOdometer)‖ < 1
  rw [PadicInt.norm_p]
  norm_num

/-- The translations by `3^n` tend strongly to the identity on odometer L². -/
theorem tendsto_chaconOdometer_translate_pow_Lp (v : Lp ℂ 2 chaconOdometerMeasure) :
    Tendsto (fun n : ℕ ↦ Lp.compMeasurePreserving
      (fun x ↦ x + ((3 : ChaconOdometer)^n))
      (chaconOdometer_translate_preserving ((3 : ChaconOdometer)^n)) v)
      atTop (𝓝 v) :=
  (tendsto_chaconOdometer_translate_Lp v).comp tendsto_chaconOdometer_pow_three

end Mixing
end

/-! ## Mixing.ChaconReturnArithmetic -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/




/-! # Spacer arithmetic for a complete ternary odometer cycle -/

section

open MeasureTheory Filter Set
open scoped Classical ENNReal

namespace Mixing

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- The residue of the odometer successor modulo a power of three. -/
noncomputable def chaconSuccessorResidue (n : ℕ) (x : ChaconOdometer) : ZMod (3^n) :=
  PadicInt.toZModPow n (x + 1)

private theorem chaconSuccessorResidue_reduce {m n : ℕ} (h : m ≤ n) (x : ChaconOdometer) :
    ZMod.cast (chaconSuccessorResidue n x) = chaconSuccessorResidue m x :=
  PadicInt.cast_toZModPow m n h (x + 1)

private theorem chaconSuccessorResidue_add_nat (n j : ℕ) (x : ChaconOdometer) :
    chaconSuccessorResidue n (x + j) = chaconSuccessorResidue n x + j := by
  unfold chaconSuccessorResidue
  rw [show x + (j : ChaconOdometer) + 1 = x + 1 + j by ring, map_add, map_natCast]

private theorem powThree_dvd_mul_powThree {m k r : ℕ} (hm : m ≤ k) :
    3^m ∣ r * 3^k :=
  (pow_dvd_pow 3 hm).trans (dvd_mul_left _ _)

private theorem chaconResidue_reduce_peak {m k r : ℕ} (hm : m ≤ k)
    {x : ChaconOdometer} (hx : chaconSuccessorResidue (k+1) x = (r * 3^k : ℕ)) :
    chaconSuccessorResidue m x = 0 := by
  have hm' : m ≤ k + 1 := hm.trans (Nat.le_succ k)
  rw [← chaconSuccessorResidue_reduce hm' x, hx, ZMod.cast_natCast (pow_dvd_pow 3 hm')]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr (powThree_dvd_mul_powThree hm)

private theorem chaconPeak_nonzero (n r : ℕ) (hr : 0 < r) (hr' : r < 3) :
    ((r * 3^n : ℕ) : ZMod (3^(n+1))) ≠ 0 := by
  have hq : 0 < (3 : ℕ)^n := pow_pos (by decide) _
  have hlt : r * 3^n < 3^(n+1) := by
    rw [pow_succ, mul_comm (3^n) 3]
    exact Nat.mul_lt_mul_of_pos_right hr' hq
  intro h
  have hv := ZMod.val_natCast_of_lt hlt
  rw [h, ZMod.val_zero] at hv
  exact (Nat.ne_of_gt (Nat.mul_pos hr hq)) hv.symm

private theorem chaconSpacer_iff_peak (x : ChaconOdometer) :
    x ∈ chaconSpacer ↔ ∃ n : ℕ, chaconSuccessorResidue (n+1) x = (2 * 3^n : ℕ) := by
  rw [mem_chaconSpacer_iff_modular]
  simp only [chaconSuccessorResidue, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]

private theorem chaconPeak_order_unique {i j r s : ℕ} {x : ChaconOdometer}
    (hr : 0 < r) (hr' : r < 3) (hs : 0 < s) (hs' : s < 3)
    (hi : chaconSuccessorResidue (i+1) x = (r * 3^i : ℕ))
    (hj : chaconSuccessorResidue (j+1) x = (s * 3^j : ℕ)) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (chaconPeak_nonzero i r hr hr' (hi.symm.trans (chaconResidue_reduce_peak h hj)))
  · exact h
  · exact False.elim (chaconPeak_nonzero j s hs hs' (hj.symm.trans (chaconResidue_reduce_peak h hi)))

private theorem chaconSpacer_of_peak_two {n : ℕ} {x : ChaconOdometer}
    (hx : chaconSuccessorResidue (n+1) x = (2 * 3^n : ℕ)) : x ∈ chaconSpacer :=
  (chaconSpacer_iff_peak x).mpr ⟨n, hx⟩

private theorem chaconSpacer_not_of_peak_one {n : ℕ} {x : ChaconOdometer}
    (hx : chaconSuccessorResidue (n+1) x = ((3^n : ℕ) : ZMod (3^(n+1)))) : x ∉ chaconSpacer := by
  intro hi
  have hx' : chaconSuccessorResidue (n+1) x = (1 * 3^n : ℕ) := by simpa only [one_mul] using hx
  obtain ⟨i, hi⟩ := (chaconSpacer_iff_peak x).mp hi
  have he := chaconPeak_order_unique (by decide : 0 < 1) (by decide : 1 < 3)
    (by decide : 0 < 2) (by decide : 2 < 3) hx' hi
  subst i
  have hq : 0 < (3 : ℕ)^n := pow_pos (by decide) _
  have hn₁ : 3^n < 3^(n+1) := by rw [pow_succ]; omega
  have hn₂ : 2 * 3^n < 3^(n+1) := by rw [pow_succ]; omega
  have heq := congrArg ZMod.val (hx.symm.trans hi)
  rw [ZMod.val_natCast_of_lt hn₁, ZMod.val_natCast_of_lt hn₂] at heq
  omega

private theorem chaconSpacer_shift_pow_iff {n : ℕ} {x : ChaconOdometer}
    (hx : chaconSuccessorResidue n x ≠ 0) :
    x + ((3^n : ℕ) : ChaconOdometer) ∈ chaconSpacer ↔ x ∈ chaconSpacer := by
  have hr (m : ℕ) (hm : m ≤ n) :
      chaconSuccessorResidue m (x + ((3^n : ℕ) : ChaconOdometer)) = chaconSuccessorResidue m x := by
    rw [chaconSuccessorResidue_add_nat]
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow 3 hm), add_zero]
  have hx' := hx
  rw [← hr n le_rfl] at hx'
  constructor
  · intro h
    obtain ⟨k, hk⟩ := (chaconSpacer_iff_peak _).mp h
    have hk' : k < n := by
      by_contra! hkn
      exact hx' (chaconResidue_reduce_peak hkn hk)
    exact chaconSpacer_of_peak_two ((hr (k+1) hk').symm.trans hk)
  · intro h
    obtain ⟨k, hk⟩ := (chaconSpacer_iff_peak _).mp h
    have hk' : k < n := by
      by_contra! hkn
      exact hx (chaconResidue_reduce_peak hkn hk)
    exact chaconSpacer_of_peak_two ((hr (k+1) hk').trans hk)

/-- Among `3^n` consecutive successors, this is the position of the one
congruent to zero modulo `3^n`. -/
noncomputable def chaconCriticalIndex (n : ℕ) (x : ChaconOdometer) : Fin (3^n) :=
  ⟨(-chaconSuccessorResidue n x).val, ZMod.val_lt _⟩

theorem chaconCriticalIndex_spec (n : ℕ) (x : ChaconOdometer) :
    chaconSuccessorResidue n (x + ((chaconCriticalIndex n x).val : ChaconOdometer)) = 0 := by
  rw [chaconSuccessorResidue_add_nat]
  change chaconSuccessorResidue n x + (((-chaconSuccessorResidue n x).val : ℕ) : ZMod (3^n)) = 0
  rw [ZMod.natCast_zmod_val, add_neg_cancel]

theorem chaconCriticalIndex_unique (n : ℕ) (x : ChaconOdometer) (j : Fin (3^n))
    (hj : chaconSuccessorResidue n (x + (j.val : ChaconOdometer)) = 0) : j = chaconCriticalIndex n x := by
  have h := chaconCriticalIndex_spec n x
  rw [chaconSuccessorResidue_add_nat] at h hj
  have he := congrArg ZMod.val (add_left_cancel (hj.trans h.symm))
  rw [ZMod.val_natCast_of_lt j.isLt, ZMod.val_natCast_of_lt (chaconCriticalIndex n x).isLt] at he
  exact Fin.ext he

private theorem chaconCriticalIndex_shift_pow (n : ℕ) (x : ChaconOdometer) :
    chaconCriticalIndex n (x + ((3^n : ℕ) : ChaconOdometer)) = chaconCriticalIndex n x := by
  have h : chaconSuccessorResidue n (x + ((3^n : ℕ) : ChaconOdometer)) =
      chaconSuccessorResidue n x := by
    rw [chaconSuccessorResidue_add_nat, ZMod.natCast_self, add_zero]
  apply Fin.ext
  change (-chaconSuccessorResidue n (x + ((3^n : ℕ) : ChaconOdometer))).val =
    (-chaconSuccessorResidue n x).val
  rw [h]

/-- The residue modulo one further power of three at the critical position. -/
noncomputable def chaconCriticalResidue (n : ℕ) (x : ChaconOdometer) : ZMod (3^(n+1)) :=
  chaconSuccessorResidue (n+1) (x + ((chaconCriticalIndex n x).val : ChaconOdometer))

theorem chaconCriticalResidue_shift_pow (n : ℕ) (x : ChaconOdometer) :
    chaconCriticalResidue n (x + ((3^n : ℕ) : ChaconOdometer)) =
      chaconCriticalResidue n x + (3^n : ℕ) := by
  unfold chaconCriticalResidue
  rw [chaconCriticalIndex_shift_pow]
  rw [show x + ((3^n : ℕ) : ChaconOdometer) + (chaconCriticalIndex n x).val =
    x + (chaconCriticalIndex n x).val + ((3^n : ℕ) : ChaconOdometer) by ring,
    chaconSuccessorResidue_add_nat]

/-- The total return time of the tower over the first `m` odometer steps. -/
noncomputable def chaconReturnSum (m : ℕ) (x : ChaconOdometer) : ℕ :=
  m + ∑ j : Fin m, if x + (j.val : ChaconOdometer) ∈ chaconSpacer then 1 else 0

/-- On the first nonzero critical residue, shifting the base by `3^n`
increases the complete-cycle return time by one. -/
theorem chaconReturnSum_shift_pow_of_critical_one (n : ℕ) (x : ChaconOdometer)
    (hx : chaconCriticalResidue n x = (3^n : ℕ)) :
    chaconReturnSum (3^n) (x + ((3^n : ℕ) : ChaconOdometer)) =
      chaconReturnSum (3^n) x + 1 := by
  let c := chaconCriticalIndex n x
  have hBefore : x + (c.val : ChaconOdometer) ∉ chaconSpacer :=
    chaconSpacer_not_of_peak_one hx
  have hAfter : x + ((3^n : ℕ) : ChaconOdometer) + (c.val : ChaconOdometer) ∈ chaconSpacer := by
    apply chaconSpacer_of_peak_two (n := n)
    have h := chaconCriticalResidue_shift_pow n x
    rw [hx, chaconCriticalResidue, chaconCriticalIndex_shift_pow] at h
    change chaconSuccessorResidue (n+1)
      (x + ((3^n : ℕ) : ChaconOdometer) + (c.val : ChaconOdometer)) =
        ((2 * 3^n : ℕ) : ZMod (3^(n+1)))
    simpa only [← Nat.cast_add, two_mul] using h
  have hOther (j : Fin (3^n)) (hj : j ≠ c) :
      x + ((3^n : ℕ) : ChaconOdometer) + (j.val : ChaconOdometer) ∈ chaconSpacer ↔
        x + (j.val : ChaconOdometer) ∈ chaconSpacer := by
    rw [show x + ((3^n : ℕ) : ChaconOdometer) + (j.val : ChaconOdometer) =
      x + j.val + ((3^n : ℕ) : ChaconOdometer) by ring]
    apply chaconSpacer_shift_pow_iff
    exact fun hz ↦ hj (chaconCriticalIndex_unique n x j hz)
  let w (y : ChaconOdometer) (j : Fin (3^n)) : ℕ :=
    if y + (j.val : ChaconOdometer) ∈ chaconSpacer then 1 else 0
  have heq (j : Fin (3^n)) :
      w (x + ((3^n : ℕ) : ChaconOdometer)) j = w x j + if j = c then 1 else 0 := by
    by_cases hj : j = c
    · subst j
      simp only [w, hBefore, hAfter, ite_true, ite_false, zero_add]
    · simp only [w, hj, hOther j hj, ite_false, add_zero]
  change 3^n + (∑ j, w (x + ((3^n : ℕ) : ChaconOdometer)) j) = 3^n + (∑ j, w x j) + 1
  simp_rw [heq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, add_assoc]

end Mixing
end

/-! ## Mixing.ChaconReturnProbability -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/




/-! # The positive-size critical residues of the Chacon odometer -/

section

open MeasureTheory Filter Set
open scoped Classical ENNReal

namespace Mixing

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- A cylinder of fixed residue has measurable preimage in the odometer. -/
theorem measurableSet_chaconSuccessorResidue_eq (n : ℕ) (r : ZMod (3^n)) :
    MeasurableSet {x | chaconSuccessorResidue n x = r} := by
  have he : {x | chaconSuccessorResidue n x = r} =
      {x : ChaconOdometer | ‖x + 1 - (r.val : ChaconOdometer)‖ ≤ ((3 : ℕ) : ℝ) ^ (-(n : ℕ) : ℤ)} := by
    ext x
    simp only [mem_ofPred_eq, chaconSuccessorResidue]
    rw [PadicInt.norm_le_pow_iff_mem_span_pow (p := 3) _ n,
      ← PadicInt.ker_toZModPow (p := 3) n, RingHom.mem_ker, map_sub, map_natCast,
      ZMod.natCast_zmod_val, sub_eq_zero]
  rw [he]
  exact measurableSet_le (by fun_prop) measurable_const

noncomputable def criticalEvent (n r : ℕ) : Set ChaconOdometer :=
  {x | chaconCriticalResidue n x = ((r * 3^n : ℕ) : ZMod (3^(n+1)))}

private theorem criticalEvent_measurable (n r : ℕ) : MeasurableSet (criticalEvent n r) := by
  have he : criticalEvent n r =
      ⋃ j : Fin (3^n), {x | chaconSuccessorResidue (n+1) (x + (j.val : ChaconOdometer)) =
        ((r * 3^n : ℕ) : ZMod (3^(n+1)))} := by
    ext x
    simp only [criticalEvent, mem_ofPred_eq, mem_iUnion]
    constructor
    · exact fun hx ↦ ⟨chaconCriticalIndex n x, hx⟩
    · rintro ⟨j, hj⟩
      have hj₀ : chaconSuccessorResidue n (x + (j.val : ChaconOdometer)) = 0 := by
        have hs := PadicInt.cast_toZModPow n (n+1) (Nat.le_succ n)
          (x + (j.val : ChaconOdometer) + 1)
        change ZMod.cast (chaconSuccessorResidue (n+1) (x + (j.val : ChaconOdometer))) =
          chaconSuccessorResidue n (x + (j.val : ChaconOdometer)) at hs
        rw [hj, ZMod.cast_natCast (pow_dvd_pow 3 (Nat.le_succ n))] at hs
        rw [← hs]
        exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_left _ _)
      rw [chaconCriticalIndex_unique n x j hj₀] at hj
      exact hj
  rw [he]
  apply MeasurableSet.iUnion
  intro j
  exact (measurable_id.add measurable_const)
    (measurableSet_chaconSuccessorResidue_eq (n+1) _)

private theorem criticalEvent_cover (n : ℕ) :
    (⋃ r : Fin 3, criticalEvent n r.val) = univ := by
  ext x
  simp only [mem_univ, iff_true, mem_iUnion]
  let v := chaconCriticalResidue n x
  have h₀ : (ZMod.cast v : ZMod (3^n)) = 0 := by
    unfold v chaconCriticalResidue
    exact (PadicInt.cast_toZModPow n (n+1) (Nat.le_succ n) _).trans (chaconCriticalIndex_spec n x)
  have hDvd : 3^n ∣ v.val := by
    rw [← ZMod.natCast_zmod_val v, ZMod.cast_natCast (pow_dvd_pow 3 (Nat.le_succ n))] at h₀
    exact (ZMod.natCast_eq_zero_iff _ _).mp h₀
  obtain ⟨r, hr⟩ := hDvd
  have hrbound : r < 3 := by
    have h := ZMod.val_lt v
    rw [hr, pow_succ] at h
    exact Nat.lt_of_mul_lt_mul_left h
  refine ⟨⟨r, hrbound⟩, ?_⟩
  change v = ((r * 3^n : ℕ) : ZMod (3^(n+1)))
  rw [mul_comm r, ← hr, ZMod.natCast_zmod_val]

private theorem criticalEvent_disjoint (n : ℕ) :
    Pairwise (fun a b : Fin 3 ↦ _root_.Disjoint (criticalEvent n a.val) (criticalEvent n b.val)) := by
  intro a b hab
  apply Set.disjoint_left.mpr
  intro x ha hb
  change chaconCriticalResidue n x = ((a.val * 3^n : ℕ) : ZMod (3^(n+1))) at ha
  change chaconCriticalResidue n x = ((b.val * 3^n : ℕ) : ZMod (3^(n+1))) at hb
  have hq : 0 < (3 : ℕ)^n := pow_pos (by decide) _
  have hlt (r : Fin 3) : r.val * 3^n < 3^(n+1) := by
    rw [pow_succ, mul_comm (3^n) 3]
    exact Nat.mul_lt_mul_of_pos_right r.isLt hq
  have h := congrArg ZMod.val (ha.symm.trans hb)
  rw [ZMod.val_natCast_of_lt (hlt a), ZMod.val_natCast_of_lt (hlt b)] at h
  exact hab (Fin.ext (Nat.eq_of_mul_eq_mul_right hq h))

private theorem criticalEvent_measure_succ (n r : ℕ) :
    chaconOdometerMeasure (criticalEvent n (r+1)) = chaconOdometerMeasure (criticalEvent n r) := by
  have hpre : (fun x : ChaconOdometer ↦ x + ((3^n : ℕ) : ChaconOdometer)) ⁻¹'
      criticalEvent n (r+1) = criticalEvent n r := by
    ext x
    change chaconCriticalResidue n (x + ((3^n : ℕ) : ChaconOdometer)) =
      (((r+1) * 3^n : ℕ) : ZMod (3^(n+1))) ↔
      chaconCriticalResidue n x = ((r * 3^n : ℕ) : ZMod (3^(n+1)))
    rw [chaconCriticalResidue_shift_pow, Nat.add_mul, one_mul, Nat.cast_add, add_right_cancel_iff]
  conv_rhs => rw [← hpre]
  exact ((chaconOdometer_translate_preserving ((3^n : ℕ) : ChaconOdometer)).measure_preimage
    (criticalEvent_measurable n (r+1)).nullMeasurableSet).symm

/-- On this cylinder union the second complete cycle crosses exactly one
more spacer than the first complete cycle. -/
noncomputable def chaconCycleGood (n : ℕ) : Set ChaconOdometer := criticalEvent n 1

theorem chaconCycleGood_measurable (n : ℕ) : MeasurableSet (chaconCycleGood n) :=
  criticalEvent_measurable n 1

/-- Each of the three critical residues has probability one third. -/
theorem chaconCycleGood_measure_real (n : ℕ) : chaconOdometerMeasure.real (chaconCycleGood n) = 1 / 3 := by
  have hTotal : chaconOdometerMeasure (criticalEvent n 0) +
      chaconOdometerMeasure (criticalEvent n 1) + chaconOdometerMeasure (criticalEvent n 2) = 1 := by
    have hsum := measure_iUnion (μ := chaconOdometerMeasure) (criticalEvent_disjoint n)
      (fun (r : Fin 3) ↦ criticalEvent_measurable n r.val)
    rw [criticalEvent_cover n, measure_univ, tsum_fintype, Fin.sum_univ_three] at hsum
    exact hsum.symm
  rw [← criticalEvent_measure_succ n 0, criticalEvent_measure_succ n 1] at hTotal
  have hr := congrArg ENNReal.toReal hTotal
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
    (measure_ne_top _ _), ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ENNReal.toReal_one] at hr
  change (chaconOdometerMeasure (criticalEvent n 1)).toReal = 1 / 3
  linarith only [hr]

theorem chaconReturnSum_shift_pow_on_good (n : ℕ) {x : ChaconOdometer}
    (hx : x ∈ chaconCycleGood n) :
    chaconReturnSum (3^n) (x + ((3^n : ℕ) : ChaconOdometer)) =
      chaconReturnSum (3^n) x + 1 :=
  chaconReturnSum_shift_pow_of_critical_one n x (by simpa only [chaconCycleGood, criticalEvent,
    mem_ofPred_eq, one_mul] using hx)

end Mixing
end

/-! ## Mixing.ChaconEigenvalueEstimate -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/





/-! # The Chacon cycle forces the eigenvalue to be one -/

section

open MeasureTheory Filter Set
open scoped Classical ENNReal Topology

namespace Mixing

/-- The return-time equations on the odometer, together with positive constant
modulus, force a unit-modulus eigenvalue to equal one. -/
theorem chacon_cycle_eigenvalue_eq_one (f : ChaconOdometer → ℂ)
    (hInt : Integrable f chaconOdometerMeasure)
    (c : ℝ) (hc : 0 < c) (hAbs : ∀ᵐ x ∂chaconOdometerMeasure, ‖f x‖ = c)
    (z : ℂ) (hz : ‖z‖ = 1)
    (hCycle : ∀ m : ℕ, ∀ᵐ x ∂chaconOdometerMeasure,
      f (x + (m : ChaconOdometer)) = z^(chaconReturnSum m x) * f x) : z = 1 := by
  let μ := chaconOdometerMeasure
  let v := hInt.toL1 f
  let q (n : ℕ) : ChaconOdometer := ((3^n : ℕ) : ChaconOdometer)
  have hq (n : ℕ) : MeasurePreserving (fun x ↦ x + q n) μ μ :=
    chaconOdometer_translate_preserving (q n)
  let d (n : ℕ) := Lp.compMeasurePreserving (fun x ↦ x + q n) (hq n) v - v
  have hq₀ : Tendsto q atTop (𝓝 0) := by
    simpa only [q, Nat.cast_pow, Nat.cast_ofNat] using tendsto_chaconOdometer_pow_three
  have htrans := (tendsto_chaconOdometer_translate_Lp_general
    (p := 1) (by norm_num) v).comp hq₀
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa only [d, Function.comp_def, sub_self] using htrans.sub (tendsto_const_nhds (x := v))
  let D (n : ℕ) (x : ChaconOdometer) : ℝ := ‖f (x + q n) - f x‖
  have hD (n : ℕ) : Integrable (D n) μ := by
    have hi : Integrable f (μ.map (fun x ↦ x + q n)) := by rw [(hq n).map_eq]; exact hInt
    exact ((hi.comp_measurable (hq n).measurable).sub hInt).norm
  have hDAE (n : ℕ) : (fun x ↦ ‖d n x‖) =ᵐ[μ] D n := by
    have hv : v =ᵐ[μ] f := hInt.coeFn_toL1
    have hout := (Lp.coeFn_compMeasurePreserving v (hq n)).trans
      ((hq n).quasiMeasurePreserving.ae_eq_comp hv)
    filter_upwards [Lp.coeFn_sub (Lp.compMeasurePreserving (fun x ↦ x + q n) (hq n) v) v,
      hv, hout] with x hx hvx htransx
    change ‖d n x‖ = ‖f (x + q n) - f x‖
    rw [hx]
    change ‖Lp.compMeasurePreserving (fun x ↦ x + q n) (hq n) v x - v x‖ = _
    rw [htransx, hvx]
    rfl
  have hnorm (n : ℕ) : (∫ x, D n x ∂μ) = ‖d n‖ := by
    rw [L1.norm_eq_integral_norm, integral_congr_ae (hDAE n)]
  have hbound (n : ℕ) : (1 / 3) * (c * ‖z - 1‖) ≤ 2 * ‖d n‖ := by
    let E := chaconCycleGood n
    have hE := chaconCycleGood_measurable n
    have hle : ∀ᵐ x ∂μ, E.indicator (fun _ ↦ c * ‖z - 1‖) x ≤ D n x + D n (x + q n) := by
      filter_upwards [hAbs, (hq n).quasiMeasurePreserving.ae hAbs, hCycle (3^n),
        (hq n).quasiMeasurePreserving.ae (hCycle (3^n))] with x hx hx' hC hC'
      by_cases hxE : x ∈ E
      · rw [indicator_of_mem hxE]
        have hC₀ : f (x + q n) = z^(chaconReturnSum (3^n) x) * f x := hC
        have hC₁ : f ((x + q n) + q n) =
            z^(chaconReturnSum (3^n) (x + q n)) * f (x + q n) := hC'
        have hShift : chaconReturnSum (3^n) (x + q n) = chaconReturnSum (3^n) x + 1 :=
          chaconReturnSum_shift_pow_on_good n hxE
        let a := z^(chaconReturnSum (3^n) x)
        have ha : ‖a‖ = 1 := by simp [a, norm_pow, hz]
        have hv : z^(chaconReturnSum (3^n) (x + q n)) = z * a := by
          rw [hShift, pow_succ']
        have hD₀ : D n x = ‖a - 1‖ * c := by
          change ‖f (x + q n) - f x‖ = _
          rw [hC₀]
          change ‖a * f x - f x‖ = _
          rw [show a * f x - f x = (a - 1) * f x by ring, norm_mul, hx]
        have hD₁ : D n (x + q n) = ‖z * a - 1‖ * c := by
          change ‖f ((x + q n) + q n) - f (x + q n)‖ = _
          rw [hC₁, hv, show (z * a) * f (x + q n) - f (x + q n) =
            (z * a - 1) * f (x + q n) by ring, norm_mul, hx']
        have htri : ‖z - 1‖ ≤ ‖z * a - 1‖ + ‖a - 1‖ := by
          calc
            ‖z - 1‖ = ‖z * a - a‖ := by
              rw [show z * a - a = (z - 1) * a by ring, norm_mul, ha, mul_one]
            _ = ‖(z * a - 1) - (a - 1)‖ := by congr 1; ring
            _ ≤ _ := norm_sub_le _ _
        rw [hD₀, hD₁]
        calc
          c * ‖z - 1‖ = ‖z - 1‖ * c := mul_comm _ _
          _ ≤ (‖z * a - 1‖ + ‖a - 1‖) * c := mul_le_mul_of_nonneg_right htri hc.le
          _ = _ := by ring
      · rw [indicator_of_notMem hxE]
        exact add_nonneg (norm_nonneg _) (norm_nonneg _)
    have hDi : Integrable (fun x ↦ D n (x + q n)) μ := by
      have hi : Integrable (D n) (μ.map (fun x ↦ x + q n)) := by rw [(hq n).map_eq]; exact hD n
      exact hi.comp_measurable (hq n).measurable
    have hs : (∫ x, D n (x + q n) ∂μ) = ∫ x, D n x ∂μ :=
      (show MeasurePreserving ((Homeomorph.addRight (q n)).toMeasurableEquiv) μ μ from hq n).integral_comp' (D n)
    have hI := integral_mono_ae ((integrable_const (c * ‖z - 1‖)).indicator hE)
      ((hD n).add hDi) hle
    rw [integral_indicator hE, setIntegral_const, smul_eq_mul, chaconCycleGood_measure_real] at hI
    change (1 / 3) * (c * ‖z - 1‖) ≤ ∫ x, D n x + D n (x + q n) ∂μ at hI
    rw [integral_add (hD n) hDi, hs, hnorm] at hI
    simpa only [two_mul] using hI
  have ht : Tendsto (fun n ↦ 2 * ‖d n‖) atTop (𝓝 0) := by
    simpa only [norm_zero, mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul hd.norm
  have hzero := le_of_tendsto_of_tendsto' tendsto_const_nhds ht hbound
  have hz0 : ‖z - 1‖ = 0 := by nlinarith [norm_nonneg (z - 1)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz0)

end Mixing
end

/-! ## Mixing.ChaconReturnDynamics -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/




/-! # Returns to the lower level of the explicit Chacon tower -/

section

open MeasureTheory Filter Set
open scoped Classical ENNReal

namespace Mixing

/-- A complete bottom-to-bottom step has return time one or two. -/
theorem chaconTower_return_one (x : ChaconOdometer) :
    chaconTowerSystem.act (Multiplicative.ofAdd (if x ∈ chaconSpacer then (2 : ℤ) else 1))
      (x, false) = (x + 1, false) := by
  by_cases h : x ∈ chaconSpacer
  · rw [ite_eq_left h, show Multiplicative.ofAdd (2 : ℤ) =
      Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 from rfl, chaconTowerSystem.act_mul]
    change chaconTowerSystem.act (Multiplicative.ofAdd 1)
      (chaconTowerSystem.act (Multiplicative.ofAdd 1) (x, false)) = _
    rw [chaconTower_bottom_step, ite_eq_left h, chaconTower_top_step x h]
  · rw [ite_eq_right h, chaconTower_bottom_step, ite_eq_right h]

theorem chaconReturnSum_succ (m : ℕ) (x : ChaconOdometer) :
    chaconReturnSum (m+1) x = chaconReturnSum m x +
      if x + (m : ChaconOdometer) ∈ chaconSpacer then 2 else 1 := by
  simp only [chaconReturnSum, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
  split <;> omega

/-- After the total of the first `m` returns, the lower level is reached at the
odometer point advanced by `m`. -/
theorem chaconTower_return_action (m : ℕ) (x : ChaconOdometer) :
    chaconTowerSystem.act (Multiplicative.ofAdd (chaconReturnSum m x : ℤ))
      (x, false) = (x + (m : ChaconOdometer), false) := by
  induction m with
  | zero =>
    simp only [chaconReturnSum, Finset.univ_eq_empty, Finset.sum_empty, add_zero, Nat.cast_zero]
    change chaconTowerSystem.act 1 (x, false) = (x, false)
    rw [chaconTowerSystem.act_one]
    rfl
  | succ m ih =>
    let k : ℤ := if x + (m : ChaconOdometer) ∈ chaconSpacer then 2 else 1
    have he : (chaconReturnSum (m+1) x : ℤ) = k + (chaconReturnSum m x : ℤ) := by
      rw [chaconReturnSum_succ, Nat.cast_add]
      unfold k
      split <;> omega
    rw [he, show Multiplicative.ofAdd (k + (chaconReturnSum m x : ℤ)) =
      Multiplicative.ofAdd k * Multiplicative.ofAdd (chaconReturnSum m x : ℤ) from rfl,
      chaconTowerSystem.act_mul]
    change chaconTowerSystem.act (Multiplicative.ofAdd
      (if x + (m : ChaconOdometer) ∈ chaconSpacer then (2 : ℤ) else 1))
      (chaconTowerSystem.act (Multiplicative.ofAdd (chaconReturnSum m x : ℤ)) (x, false)) = _
    rw [ih, chaconTower_return_one]
    simp only [Nat.cast_succ, add_assoc]

/-- Removing the tower normalization amounts to multiplying by its total mass. -/
theorem chaconTower_raw_eq_scaled :
    twoLevelTowerRawMeasure chaconOdometerMeasure chaconSpacer =
      (1 + chaconOdometerMeasure chaconSpacer) • chaconTowerSystem.measure := by
  change _ = (1 + chaconOdometerMeasure chaconSpacer) •
    twoLevelTowerMeasure chaconOdometerMeasure chaconSpacer
  rw [twoLevelTowerMeasure, smul_smul, ENNReal.mul_inv_cancel (by simp)
    (ENNReal.add_ne_top.mpr ⟨by simp, measure_ne_top _ _⟩), one_smul]

theorem chaconTower_bottom_dominated : chaconOdometerMeasure.map towerBottom ≤
    (1 + chaconOdometerMeasure chaconSpacer) • chaconTowerSystem.measure := by
  rw [← chaconTower_raw_eq_scaled]
  apply Measure.le_iff'.mpr
  intro A
  change chaconOdometerMeasure.map towerBottom A ≤
    (chaconOdometerMeasure.map towerBottom +
      (chaconOdometerMeasure.restrict chaconSpacer).map towerTop) A
  rw [Measure.add_apply]
  exact le_self_add

/-- Almost-everywhere properties on the tower restrict to the bottom level
with the odometer probability measure. -/
theorem ae_chaconTower_bottom {P : ChaconOdometer × Bool → Prop}
    (hP : MeasurableSet {x | P x}) (h : ∀ᵐ x ∂chaconTowerSystem.measure, P x) :
    ∀ᵐ x ∂chaconOdometerMeasure, P (x, false) := by
  have hm : Measurable (towerBottom : ChaconOdometer → ChaconOdometer × Bool) :=
    measurable_id.prodMk measurable_const
  exact (ae_map_iff hm.aemeasurable hP).mp
    ((Measure.absolutelyContinuous_of_le_smul chaconTower_bottom_dominated).ae_le h)

/-- L² functions on the tower restrict to L² functions on the bottom level. -/
theorem memLp_chaconTower_bottom {f : ChaconOdometer × Bool → ℂ}
    (h : MemLp f 2 chaconTowerSystem.measure) :
    MemLp (fun x ↦ f (x, false)) 2 chaconOdometerMeasure := by
  have hm : Measurable (towerBottom : ChaconOdometer → ChaconOdometer × Bool) :=
    measurable_id.prodMk measurable_const
  exact (h.of_measure_le_smul (ENNReal.add_ne_top.mpr ⟨by simp, measure_ne_top _ _⟩)
    chaconTower_bottom_dominated).comp_of_map hm.aemeasurable

/-- A property true almost everywhere on the bottom and on the occupied top is
true almost everywhere on the entire tower. -/
theorem ae_chaconTower_of_bottom_and_top {P : ChaconOdometer × Bool → Prop}
    (hP : MeasurableSet {x | P x})
    (h₀ : ∀ᵐ x ∂chaconOdometerMeasure, P (x, false))
    (h₁ : ∀ᵐ x ∂chaconOdometerMeasure.restrict chaconSpacer, P (x, true)) :
    ∀ᵐ x ∂chaconTowerSystem.measure, P x := by
  have hm₀ : Measurable (towerBottom : ChaconOdometer → ChaconOdometer × Bool) :=
    measurable_id.prodMk measurable_const
  have hm₁ : Measurable (towerTop : ChaconOdometer → ChaconOdometer × Bool) :=
    measurable_id.prodMk measurable_const
  change ∀ᵐ x ∂twoLevelTowerMeasure chaconOdometerMeasure chaconSpacer, P x
  unfold twoLevelTowerMeasure twoLevelTowerRawMeasure
  apply Measure.ae_smul_measure
  rw [ae_add_measure_iff]
  exact ⟨(ae_map_iff hm₀.aemeasurable hP).mpr h₀, (ae_map_iff hm₁.aemeasurable hP).mpr h₁⟩

end Mixing
end

/-! ## Mixing.CyclicSpectral -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/








/-! # The commutative operator algebra of a unitary representation -/

section

open Filter Set WeakDual
open scoped ComplexConjugate InnerProductSpace IsMulCommutative Topology

namespace Mixing

variable {G H : Type*} [Group G] [IsMulCommutative G] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

noncomputable section

variable (U : G →* (H ≃ₗᵢ[ℂ] H))

/-- The bounded operators in the norm-closed unital star algebra generated by the action. -/
def spectralAlgebra : StarSubalgebra ℂ (H →L[ℂ] H) :=
  (StarAlgebra.adjoin ℂ (Set.range (linearRepresentation U))).topologicalClosure

theorem linearRepresentation_star (g : G) :
    star (linearRepresentation U g) = linearRepresentation U g⁻¹ := by
  change (U g : H →L[ℂ] H).adjoint = (U g⁻¹ : H →L[ℂ] H)
  rw [LinearIsometryEquiv.adjoint_eq_symm, map_inv]
  rfl

omit [CompleteSpace H] in
theorem linearRepresentation_commute (a b : G) :
    Commute (linearRepresentation U a) (linearRepresentation U b) := by
  change linearRepresentation U a * linearRepresentation U b =
    linearRepresentation U b * linearRepresentation U a
  rw [← map_mul, ← map_mul, mul_comm' a b]

instance spectralAlgebra_isMulCommutative : IsMulCommutative (spectralAlgebra U) := by
  let _ : IsMulCommutative (StarAlgebra.adjoin ℂ (Set.range (linearRepresentation U))) := by
    apply StarAlgebra.isMulCommutative_adjoin
    · rintro _ ⟨g, rfl⟩
      exact ⟨linearRepresentation_star U g ▸ linearRepresentation_commute U g⁻¹ g⟩
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
      exact linearRepresentation_commute U a b
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
      rw [linearRepresentation_star]
      exact linearRepresentation_commute U a b⁻¹
  unfold spectralAlgebra
  infer_instance

instance spectralAlgebra_cstarAlgebra : CStarAlgebra (spectralAlgebra U) :=
  StarSubalgebra.cstarAlgebra _ (h_closed := StarSubalgebra.isClosed_topologicalClosure _)

instance spectralAlgebra_commCStarAlgebra : CommCStarAlgebra (spectralAlgebra U) := inferInstance

/-- The original unitary operators take values in their generated C⋆-algebra. -/
def spectralGenerator : G →* spectralAlgebra U where
  toFun g := ⟨linearRepresentation U g,
    StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ ⟨g, rfl⟩)⟩
  map_one' := Subtype.ext (by
    change linearRepresentation U 1 = 1
    ext x
    change U 1 x = x
    rw [map_one]
    rfl)
  map_mul' a b := Subtype.ext (map_mul (linearRepresentation U) a b)

theorem spectralGenerator_star (g : G) :
    star (spectralGenerator U g) = spectralGenerator U g⁻¹ :=
  Subtype.ext (linearRepresentation_star U g)

/-- The compact Gelfand spectrum of the operator algebra. -/
abbrev RepresentationSpectrum := characterSpace ℂ (spectralAlgebra U)

/-- The inverse Gelfand transform, interpreted as a bounded Hilbert-space operator. -/
def spectralCalculus : C(RepresentationSpectrum U, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H) :=
  (StarSubalgebra.subtype (spectralAlgebra U)).comp
    (gelfandStarTransform (spectralAlgebra U)).symm.toStarAlgHom

/-- Evaluation of a spectrum point on the original generators gives a unitary character. -/
def spectralPointCharacter (z : RepresentationSpectrum U) : G →* Circle where
  toFun g := ⟨z (spectralGenerator U g), by
    apply mem_sphere_zero_iff_norm.mpr
    let f := gelfandStarTransform (spectralAlgebra U)
    have he : conj (z (spectralGenerator U g)) * z (spectralGenerator U g) = 1 := by
      have h : star (spectralGenerator U g) * spectralGenerator U g = 1 := by
        rw [spectralGenerator_star, ← map_mul, inv_mul_cancel, map_one]
      have hEval (a : spectralAlgebra U) : f a z = z a := rfl
      have heq := congrArg (fun a : spectralAlgebra U => f a z) h
      simpa only [map_mul, map_star, map_one, ContinuousMap.mul_apply, ContinuousMap.star_apply,
        ContinuousMap.one_apply, Complex.star_def, hEval] using heq
    have hn := congrArg norm he
    rw [norm_mul, Complex.norm_conj, norm_one] at hn
    nlinarith [norm_nonneg (z (spectralGenerator U g))]⟩
  map_one' := Subtype.ext (by
    change z (spectralGenerator U 1) = 1
    rw [map_one, map_one])
  map_mul' a b := Subtype.ext (by
    change z (spectralGenerator U (a * b)) = z (spectralGenerator U a) * z (spectralGenerator U b)
    rw [map_mul, map_mul])

/-- The continuous function on the spectrum for a single group element. -/
def spectralCoefficient (g : G) : C(RepresentationSpectrum U, ℂ) :=
  gelfandStarTransform (spectralAlgebra U) (spectralGenerator U g)

theorem spectralCoefficient_apply (g : G) (z : RepresentationSpectrum U) :
    spectralCoefficient U g z = (spectralPointCharacter U z g : ℂ) := rfl

theorem spectralCalculus_spectralCoefficient (g : G) :
    spectralCalculus U (spectralCoefficient U g) = linearRepresentation U g := by
  let Γ := gelfandStarTransform (spectralAlgebra U)
  change ((Γ.symm (Γ (spectralGenerator U g)) : spectralAlgebra U) : H →L[ℂ] H) = _
  rw [Γ.symm_apply_apply]
  rfl

/-- A finitely supported coefficient vector evaluated as a trigonometric polynomial. -/
def trigonometricPolynomial (a : G →₀ ℂ) (χ : G →* Circle) : ℂ :=
  a.sum (fun g c => c * (χ g : ℂ))

/-- The same polynomial evaluated at the represented operators. -/
def trigonometricOperator (a : G →₀ ℂ) : H →L[ℂ] H :=
  a.sum (fun g c => c • linearRepresentation U g)

/-- The polynomial made into a continuous function on the representation spectrum. -/
def spectralPolynomial (a : G →₀ ℂ) : C(RepresentationSpectrum U, ℂ) :=
  a.sum (fun g c => c • spectralCoefficient U g)

theorem spectralPolynomial_apply (a : G →₀ ℂ) (z : RepresentationSpectrum U) :
    spectralPolynomial U a z = trigonometricPolynomial a (spectralPointCharacter U z) := by
  simp only [spectralPolynomial, trigonometricPolynomial, Finsupp.sum, ContinuousMap.sum_apply,
    ContinuousMap.smul_apply, smul_eq_mul, spectralCoefficient_apply]

theorem spectralCalculus_spectralPolynomial (a : G →₀ ℂ) :
    spectralCalculus U (spectralPolynomial U a) = trigonometricOperator U a := by
  simp only [spectralPolynomial, trigonometricOperator, Finsupp.sum, map_sum, map_smul,
    spectralCalculus_spectralCoefficient]

theorem spectralCalculus_norm (f : C(RepresentationSpectrum U, ℂ)) :
    ‖spectralCalculus U f‖ = ‖f‖ := by
  let Γ := gelfandStarTransform (spectralAlgebra U)
  have h : Isometry Γ := gelfandTransform_isometry (spectralAlgebra U)
  have hn := h.norm_map_of_map_zero (map_zero Γ) (Γ.symm f)
  rw [Γ.apply_symm_apply] at hn
  exact hn.symm

theorem spectralPointCharacter_injective : Function.Injective (spectralPointCharacter U) := by
  intro z w he
  let Γ := gelfandStarTransform (spectralAlgebra U)
  let φ : spectralAlgebra U →⋆ₐ[ℂ] ℂ := (ContinuousMap.evalStarAlgHom ℂ ℂ z).comp Γ.toStarAlgHom
  let ψ : spectralAlgebra U →⋆ₐ[ℂ] ℂ := (ContinuousMap.evalStarAlgHom ℂ ℂ w).comp Γ.toStarAlgHom
  have hφ : Continuous φ := map_continuous z
  have hψ : Continuous ψ := map_continuous w
  have h : φ = ψ := by
    apply StarAlgHom.ext_topologicalClosure hφ hψ
    apply StarAlgHom.ext_adjoin
    rintro ⟨a, ha⟩ ⟨g, rfl⟩
    change (spectralPointCharacter U z g : ℂ) = (spectralPointCharacter U w g : ℂ)
    rw [he]
  exact DFunLike.ext z w (fun a => congrArg (fun F : spectralAlgebra U →⋆ₐ[ℂ] ℂ => F a) h)

end

end Mixing
end

/-! ## Mixing.CyclicMeasure -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/






/-! # Spectral measures of vectors -/

section

open Filter MeasureTheory Set
open scoped CompactlySupported ComplexConjugate ENNReal InnerProductSpace Topology

namespace Mixing

variable {G H : Type*} [Group G] [IsMulCommutative G] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

noncomputable section

variable (U : G →* (H ≃ₗᵢ[ℂ] H))

instance : MeasurableSpace (RepresentationSpectrum U) := borel _
instance : BorelSpace (RepresentationSpectrum U) := ⟨rfl⟩

variable {X : Type*} [TopologicalSpace X]

/-- A real continuous test function regarded as a complex-valued test function. -/
def complexify (f : C(X, ℝ)) : C(X, ℂ) :=
  ⟨fun z => Complex.ofReal (f z), Complex.continuous_ofReal.comp f.continuous⟩

@[simp] theorem complexify_apply (f : C(X, ℝ)) (z : X) :
    complexify f z = Complex.ofReal (f z) := rfl

theorem complexify_add (f g : C(X, ℝ)) : complexify (f + g) = complexify f + complexify g := by
  ext z
  simp [complexify_apply]

theorem complexify_real_smul (a : ℝ) (f : C(X, ℝ)) :
    complexify (a • f) = (a : ℂ) • complexify f := by
  ext z
  simp [complexify_apply, smul_eq_mul]

theorem complexify_star (f : C(X, ℝ)) : star (complexify f) = complexify f := by
  ext z
  simp [ContinuousMap.star_apply, complexify_apply]

theorem complexify_one : complexify (1 : C(X, ℝ)) = 1 := by
  ext z
  simp

theorem complexify_sqrt_mul_self {f : C(X, ℝ)} (hf : ∀ z, 0 ≤ f z) :
    let g : C(X, ℝ) := ⟨fun z => Real.sqrt (f z), Real.continuous_sqrt.comp f.continuous⟩
    complexify g * complexify g = complexify f := by
  intro g
  ext z
  simp only [ContinuousMap.mul_apply, complexify_apply, ← Complex.ofReal_mul]
  exact congrArg Complex.ofReal (Real.mul_self_sqrt (hf z))

/-- Evaluation of the calculus on a vector is a positive functional on
real-valued test functions. -/
def vectorStateLinear (x : H) : C(RepresentationSpectrum U, ℝ) →ₗ[ℝ] ℝ where
  toFun f := (⟪x, spectralCalculus U (complexify f) x⟫_ℂ).re
  map_add' f g := by
    rw [complexify_add, map_add]
    simp only [add_apply, inner_add_right, Complex.add_re]
  map_smul' a f := by
    rw [complexify_real_smul, map_smul]
    simp only [smul_apply, inner_smul_right, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, RingHom.id_apply, smul_eq_mul]

theorem vectorStateLinear_nonneg (x : H) (f : C(RepresentationSpectrum U, ℝ))
    (hf : 0 ≤ f) : 0 ≤ vectorStateLinear U x f := by
  let g : C(RepresentationSpectrum U, ℝ) :=
    ⟨fun z => Real.sqrt (f z), Real.continuous_sqrt.comp f.continuous⟩
  let A := spectralCalculus U (complexify g)
  have hStar : A.adjoint = A := by
    change star (spectralCalculus U (complexify g)) = spectralCalculus U (complexify g)
    rw [← map_star, complexify_star]
  have hg : complexify g * complexify g = complexify f :=
    complexify_sqrt_mul_self (fun z => hf z)
  change 0 ≤ (⟪x, spectralCalculus U (complexify f) x⟫_ℂ).re
  rw [← hg, map_mul]
  change 0 ≤ (⟪x, A (A x)⟫_ℂ).re
  have h := A.adjoint_inner_right x (A x)
  rw [hStar] at h
  rw [h]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) (A x)).ge.trans' (sq_nonneg _)

theorem vectorStateLinear_mono (x : H) : Monotone (vectorStateLinear U x) := by
  intro f g hfg
  have hSub : 0 ≤ g - f := fun z => sub_nonneg.mpr (hfg z)
  have h := vectorStateLinear_nonneg U x (g - f) hSub
  rwa [map_sub, sub_nonneg] at h

/-- The real-valued positive functional used in the Riesz–Markov construction. -/
def vectorState (x : H) : C_c(RepresentationSpectrum U, ℝ) →ₚ[ℝ] ℝ where
  toLinearMap :=
    (vectorStateLinear U x).comp
      ({ toFun := fun f => f.toContinuousMap
         map_add' := by intros; rfl
         map_smul' := by intros; rfl } :
        C_c(RepresentationSpectrum U, ℝ) →ₗ[ℝ] C(RepresentationSpectrum U, ℝ))
  monotone' _ _ hfg := vectorStateLinear_mono U x hfg

/-- The finite positive spectral measure of a vector on the representation spectrum. -/
def vectorSpectralMeasure (x : H) : Measure (RepresentationSpectrum U) :=
  RealRMK.rieszMeasure (vectorState U x)

instance vectorSpectralMeasure_isFinite (x : H) : IsFiniteMeasure (vectorSpectralMeasure U x) := by
  constructor
  let f : C_c(RepresentationSpectrum U, ℝ) :=
    { toFun := 1
      hasCompactSupport' := HasCompactSupport.of_compactSpace 1 }
  apply (RealRMK.rieszMeasure_le_of_eq_one (Λ := vectorState U x)
    (f := f) (fun _ => zero_le_one) isCompact_univ (fun _ _ => rfl)).trans_lt
  exact ENNReal.ofReal_lt_top

theorem integral_vectorSpectralMeasure_real (x : H) (f : C(RepresentationSpectrum U, ℝ)) :
    ∫ z, f z ∂vectorSpectralMeasure U x = (⟪x, spectralCalculus U (complexify f) x⟫_ℂ).re := by
  let fc : C_c(RepresentationSpectrum U, ℝ) :=
    { toContinuousMap := f
      hasCompactSupport' := HasCompactSupport.of_compactSpace _ }
  have h := RealRMK.integral_rieszMeasure (vectorState U x) fc
  change (∫ z, f z ∂vectorSpectralMeasure U x) = _ at h
  exact h

theorem inner_spectralCalculus_complexify_im (x : H) (f : C(RepresentationSpectrum U, ℝ)) :
    (⟪x, spectralCalculus U (complexify f) x⟫_ℂ).im = 0 := by
  let A := spectralCalculus U (complexify f)
  have hStar : A.adjoint = A := by
    change star (spectralCalculus U (complexify f)) = spectralCalculus U (complexify f)
    rw [← map_star, complexify_star]
  have he : conj ⟪x, A x⟫_ℂ = ⟪x, A x⟫_ℂ := by
    rw [inner_conj_symm, ← A.adjoint_inner_right, hStar]
  have h := congrArg Complex.im he
  rw [Complex.conj_im] at h
  exact neg_eq_self.mp h

theorem integral_vectorSpectralMeasure_complexify (x : H) (f : C(RepresentationSpectrum U, ℝ)) :
    ∫ z, complexify f z ∂vectorSpectralMeasure U x =
      ⟪x, spectralCalculus U (complexify f) x⟫_ℂ := by
  have h := integral_ofReal (𝕜 := ℂ) (f := ⇑f) (μ := vectorSpectralMeasure U x)
  rw [integral_vectorSpectralMeasure_real U x f] at h
  change (∫ z, Complex.ofReal (f z) ∂vectorSpectralMeasure U x) = _
  refine h.trans ?_
  exact Complex.ext (by simp) (by
    change 0 = (⟪x, spectralCalculus U (complexify f) x⟫_ℂ).im
    exact (inner_spectralCalculus_complexify_im U x f).symm)

set_option maxHeartbeats 1200000 in
/-- Riesz representation of the complex vector state. -/
theorem integral_vectorSpectralMeasure (x : H) (f : C(RepresentationSpectrum U, ℂ)) :
    ∫ z, f z ∂vectorSpectralMeasure U x = ⟪x, spectralCalculus U f x⟫_ℂ := by
  let re : C(RepresentationSpectrum U, ℝ) := ⟨fun z => (f z).re, Complex.continuous_re.comp f.continuous⟩
  let im : C(RepresentationSpectrum U, ℝ) := ⟨fun z => (f z).im, Complex.continuous_im.comp f.continuous⟩
  have hf : f = complexify re + Complex.I • complexify im := by
    ext z
    change f z = Complex.ofReal (f z).re + Complex.I * Complex.ofReal (f z).im
    exact (Complex.re_add_im (f z)).symm.trans (by rw [mul_comm Complex.I])
  rw [hf, map_add, map_smul, add_apply, smul_apply, inner_add_right, inner_smul_right]
  have hRe := (complexify re).continuous.integrable_of_hasCompactSupport
    (μ := vectorSpectralMeasure U x) (HasCompactSupport.of_compactSpace _)
  have hIm := (complexify im).continuous.integrable_of_hasCompactSupport
    (μ := vectorSpectralMeasure U x) (HasCompactSupport.of_compactSpace _)
  refine (integral_add hRe (hIm.smul Complex.I)).trans ?_
  exact congrArg₂ (· + ·) (integral_vectorSpectralMeasure_complexify U x re)
    ((integral_smul (μ := vectorSpectralMeasure U x) Complex.I (⇑(complexify im))).trans
      (congrArg (Complex.I • ·) (integral_vectorSpectralMeasure_complexify U x im)))

theorem vectorSpectralMeasure_mass (x : H) :
    (vectorSpectralMeasure U x Set.univ).toReal = ‖x‖ ^ 2 := by
  have h := integral_vectorSpectralMeasure_real U x (1 : C(RepresentationSpectrum U, ℝ))
  have hRe : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  change (vectorSpectralMeasure U x).real Set.univ = _
  simpa only [ContinuousMap.one_apply, integral_const, smul_eq_mul, mul_one, complexify_one,
    map_one, one_apply_eq_self, hRe] using h

/-- The matrix coefficient of a trigonometric polynomial is integrated against
the vector's spectral measure. -/
theorem integral_spectralPolynomial (x : H) (a : G →₀ ℂ) :
    ∫ z, trigonometricPolynomial a (spectralPointCharacter U z) ∂vectorSpectralMeasure U x =
      ⟪x, trigonometricOperator U a x⟫_ℂ := by
  simpa only [spectralPolynomial_apply, spectralCalculus_spectralPolynomial] using
    integral_vectorSpectralMeasure U x (spectralPolynomial U a)

end

end Mixing
end

/-! ## Mixing.CyclicL2 -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/







/-! # Realizing the cyclic spectral measure in the original Hilbert space -/

section

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace Topology

namespace Mixing

variable {G H : Type*} [Group G] [IsMulCommutative G] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

noncomputable section

variable (U : G →* (H ≃ₗᵢ[ℂ] H))

instance vectorSpectralMeasure_regular (x : H) : (vectorSpectralMeasure U x).Regular :=
  RealRMK.regular_rieszMeasure _

/-- Apply a continuous spectral multiplier to the chosen vector. -/
def spectralVectorLinear (x : H) : C(RepresentationSpectrum U, ℂ) →ₗ[ℂ] H where
  toFun f := spectralCalculus U f x
  map_add' f g := by rw [map_add, add_apply]
  map_smul' a f := by rw [map_smul, smul_apply, RingHom.id_apply]

set_option maxHeartbeats 1200000 in
theorem spectralVectorLinear_inner (x : H) (f g : C(RepresentationSpectrum U, ℂ)) :
    ⟪spectralVectorLinear U x f, spectralVectorLinear U x g⟫_ℂ =
      ∫ z, g z * conj (f z) ∂vectorSpectralMeasure U x := by
  change ⟪spectralCalculus U f x, spectralCalculus U g x⟫_ℂ = _
  rw [← ContinuousLinearMap.adjoint_inner_right]
  change ⟪x, (star (spectralCalculus U f) * spectralCalculus U g) x⟫_ℂ = _
  rw [← map_star, ← map_mul, ← integral_vectorSpectralMeasure]
  apply integral_congr_ae
  exact .of_forall fun z => by
    change conj (f z) * g z = g z * conj (f z)
    exact mul_comm _ _

theorem spectralVectorLinear_norm (x : H) (f : C(RepresentationSpectrum U, ℂ)) :
    ‖spectralVectorLinear U x f‖ = ‖ContinuousMap.toLp 2 (vectorSpectralMeasure U x) ℂ f‖ := by
  have h := (spectralVectorLinear_inner U x f f).trans
    (ContinuousMap.inner_toLp (vectorSpectralMeasure U x) f f).symm
  have hNorm := congrArg Complex.re h
  simp only [show ∀ y : H, (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ),
    show ∀ y : Lp ℂ 2 (vectorSpectralMeasure U x), (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2
      from inner_self_eq_norm_sq (𝕜 := ℂ)] at hNorm
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hNorm

/-- The vector's cyclic spectral isometry, extending continuous multipliers to
all of the spectral `L²` space. -/
def cyclicSpectralIsometry (x : H) : Lp ℂ 2 (vectorSpectralMeasure U x) →ₗᵢ[ℂ] H :=
  (spectralVectorLinear U x).extendOfIsometry
    (ContinuousMap.toLp_denseRange (p := 2) ℂ (vectorSpectralMeasure U x) ℂ ENNReal.ofNat_ne_top)
    (spectralVectorLinear_norm U x)

theorem cyclicSpectralIsometry_toLp (x : H) (f : C(RepresentationSpectrum U, ℂ)) :
    cyclicSpectralIsometry U x (ContinuousMap.toLp 2 (vectorSpectralMeasure U x) ℂ f) =
      spectralCalculus U f x :=
  LinearMap.extendOfIsometry_eq _ _ _ f

theorem inner_cyclicSpectralIsometry_spectralCalculus (x : H)
    (w : Lp ℂ 2 (vectorSpectralMeasure U x)) (f : C(RepresentationSpectrum U, ℂ)) :
    ⟪cyclicSpectralIsometry U x w, spectralCalculus U f x⟫_ℂ =
      ⟪w, ContinuousMap.toLp 2 (vectorSpectralMeasure U x) ℂ f⟫_ℂ := by
  rw [← cyclicSpectralIsometry_toLp]
  exact (cyclicSpectralIsometry U x).inner_map_map _ _

theorem inner_cyclicSpectralIsometry_indicator (x : H)
    {A : Set (RepresentationSpectrum U)} (hA : MeasurableSet A)
    (f : C(RepresentationSpectrum U, ℂ)) :
    ⟪cyclicSpectralIsometry U x (indicatorConstLp 2 hA (measure_ne_top _ _) (1 : ℂ)),
      spectralCalculus U f x⟫_ℂ =
      ∫ z in A, f z ∂vectorSpectralMeasure U x := by
  rw [inner_cyclicSpectralIsometry_spectralCalculus, L2.inner_indicatorConstLp_one]
  exact integral_congr_ae ((ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
    (vectorSpectralMeasure U x) f).filter_mono ae_restrict_le)

/-- A vector in an ultrafilter operator's kernel has no spectral atoms.
The test vector for a point mass is the image of its indicator under the
cyclic spectral isometry. Its matrix coefficient has constant nonzero
modulus if the point mass is positive. -/
theorem vectorSpectralMeasure_noAtoms_of_ultrafilterOperator_apply_eq_zero
    (x : H) (p : Ultrafilter G) (hx : ultrafilterOperator U p x = 0) :
    NullSingletonClass (vectorSpectralMeasure U x) := by
  constructor
  intro z
  let μ := vectorSpectralMeasure U x
  let A := ({z} : Set (RepresentationSpectrum U))
  have hA : MeasurableSet A := measurableSet_singleton _
  let w := cyclicSpectralIsometry U x (indicatorConstLp 2 hA (measure_ne_top _ _) (1 : ℂ))
  have hcoeff (g : G) : ⟪w, U g x⟫_ℂ = (μ.real A : ℂ) * spectralCoefficient U g z := by
    change ⟪w, linearRepresentation U g x⟫_ℂ = _
    rw [← spectralCalculus_spectralCoefficient U g]
    change ⟪cyclicSpectralIsometry U x (indicatorConstLp 2 hA (measure_ne_top _ _) (1 : ℂ)),
      spectralCalculus U (spectralCoefficient U g) x⟫_ℂ = _
    rw [inner_cyclicSpectralIsometry_indicator U x hA]
    change (∫ t in {z}, spectralCoefficient U g t ∂μ) = _
    rw [integral_singleton]
    rfl
  have hNorm (g : G) : ‖⟪w, U g x⟫_ℂ‖ = μ.real A := by
    rw [hcoeff, norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg,
      spectralCoefficient_apply, Circle.norm_coe, mul_one]
  have hlim := (tendsto_ultrafilterOperator_coeff U p w x).norm
  have hzero : μ.real A = 0 := by
    rw [hx, inner_zero_right, norm_zero] at hlim
    have he : Tendsto (fun g : G => ‖⟪w, U g x⟫_ℂ‖) (p : Filter G) (𝓝 (μ.real A)) :=
      tendsto_const_nhds.congr' (.of_forall fun g => (hNorm g).symm)
    exact tendsto_nhds_unique he hlim
  exact (measureReal_eq_zero_iff (measure_ne_top μ A)).mp hzero

end

end Mixing
end

/-! ## Mixing.SpectralDual -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/





/-! # Spectral measures on the Pontryagin dual -/

section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Mixing Topology

namespace Mixing

variable {G : Type*} [Group G]

noncomputable section

/-- The Pontryagin dual endowed with its compact-open topology for discrete G. -/
abbrev DiscreteDual (G : Type*) [Group G] := @PontryaginDual G _ ⊥

instance : MeasurableSpace (DiscreteDual G) := borel _
instance : BorelSpace (DiscreteDual G) := ⟨rfl⟩

instance discreteDual_compactSpace : CompactSpace (DiscreteDual G) := by
  let _ : TopologicalSpace G := ⊥
  let _ : DiscreteTopology G := ⟨rfl⟩
  change CompactSpace (G →ₜ* Circle)
  infer_instance

/-- Evaluation of a character at a fixed group element, as a circle-valued continuous map. -/
def dualEvaluation (g : G) : C(DiscreteDual G, Circle) := by
  let _ : TopologicalSpace G := ⊥
  exact (⟨fun χ : G →ₜ* Circle => χ g, continuous_eval_const g⟩ : C(G →ₜ* Circle, Circle))

variable {H : Type*} [IsMulCommutative G] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

variable (U : G →* (H ≃ₗᵢ[ℂ] H))

/-- A spectrum point gives a continuous character of discrete G. -/
def spectralPointDual (z : RepresentationSpectrum U) : DiscreteDual G := by
  let _ : TopologicalSpace G := ⊥
  let _ : DiscreteTopology G := ⟨rfl⟩
  exact ⟨spectralPointCharacter U z, continuous_of_discreteTopology⟩

theorem spectralPointDual_continuous : Continuous (spectralPointDual U) := by
  let _ : TopologicalSpace G := ⊥
  let _ : DiscreteTopology G := ⟨rfl⟩
  change Continuous (fun z : RepresentationSpectrum U => (spectralPointDual U z : G →ₜ* Circle))
  apply ContinuousMonoidHom.continuous_of_continuous_uncurry
  rw [continuous_iff_continuousAt]
  rintro ⟨z, g⟩
  have hg : ∀ᶠ t : RepresentationSpectrum U × G in 𝓝 (z, g), t.2 = g := by
    have h : ∀ᶠ g' in 𝓝 g, g' = g := (isOpen_discrete _).mem_nhds (Set.mem_singleton g)
    exact (continuous_snd.tendsto (z, g)).eventually h
  have hc : Continuous (fun z' : RepresentationSpectrum U => dualEvaluation g (spectralPointDual U z')) := by
    exact (spectralCoefficient U g).continuous.subtype_mk _
  have ht := (hc.comp continuous_fst).tendsto (z, g)
  apply ht.congr'
  filter_upwards [hg] with t ht
  change spectralPointCharacter U t.1 g = spectralPointCharacter U t.1 t.2
  rw [ht]

theorem spectralPointDual_injective : Function.Injective (spectralPointDual U) := by
  intro z w h
  apply spectralPointCharacter_injective U
  ext g
  exact congrArg (fun χ => (dualEvaluation g χ : ℂ)) h

/-- The spectral measure of the vector on the paper's common frequency space. -/
def dualVectorSpectralMeasure (x : H) : Measure (DiscreteDual G) :=
  (vectorSpectralMeasure U x).map (spectralPointDual U)

instance dualVectorSpectralMeasure_isFinite (x : H) : IsFiniteMeasure (dualVectorSpectralMeasure U x) :=
  Measure.isFiniteMeasure_map _ _

instance dualVectorSpectralMeasure_regular (x : H) : (dualVectorSpectralMeasure U x).Regular := by
  have : (dualVectorSpectralMeasure U x).InnerRegular :=
    Measure.InnerRegular.map_of_continuous (spectralPointDual_continuous U)
  infer_instance

/-- The Fourier coefficient at a group element, with the convention linear
in the acted-on vector. -/
def spectralFourier (μ : Measure (DiscreteDual G)) (g : G) : ℂ :=
  ∫ χ, (dualEvaluation g χ : ℂ) ∂μ

theorem spectralFourier_dualVectorSpectralMeasure (x : H) (g : G) :
    spectralFourier (dualVectorSpectralMeasure U x) g = ⟪x, U g x⟫_ℂ := by
  unfold spectralFourier dualVectorSpectralMeasure
  rw [integral_map (spectralPointDual_continuous U).measurable.aemeasurable]
  · calc
      _ = ∫ z, spectralCoefficient U g z ∂vectorSpectralMeasure U x :=
        integral_congr_ae (.of_forall fun _ => rfl)
      _ = _ := by
        rw [integral_vectorSpectralMeasure, spectralCalculus_spectralCoefficient]
        rfl
  · exact (continuous_subtype_val.comp (dualEvaluation g).continuous).aestronglyMeasurable

/-- The spectral Fourier formulation of ultrafilter mixing before passing to
a maximal spectral type. The tested family is `βG+P`. -/
theorem isUMixing_iff_all_vector_fourier_vanish (P : Set (Ultrafilter G)) :
    IsUMixing U P ↔ ∀ x : H, ∀ p ∈ P, ∀ q : Ultrafilter G,
      Tendsto (spectralFourier (dualVectorSpectralMeasure U x))
        ((q * p : Ultrafilter G) : Filter G) (𝓝 0) := by
  constructor
  · intro hU x p hp q
    have hzero : ultrafilterOperator U (q * p) = 0 := by
      rw [ultrafilterOperator_mul, hU p hp, mul_zero]
    rw [funext (spectralFourier_dualVectorSpectralMeasure U x)]
    simpa only [hzero, zero_apply, inner_zero_right] using
      tendsto_ultrafilterOperator_coeff U (q * p) x x
  · intro hU p hp
    apply ContinuousLinearMap.coe_injective
    rw [ContinuousLinearMap.toLinearMap_zero, ← inner_map_self_eq_zero]
    intro x
    have hlim := tendsto_ultrafilterOperator_coeff U (pure 1 * p) x x
    have heq : (pure 1 : Ultrafilter G) * p = p := by
      apply Ultrafilter.coe_inj.mp
      ext S
      change (∀ᶠ a in ((pure 1 * p : Ultrafilter G) : Filter G), a ∈ S) ↔
        ∀ᶠ a in (p : Filter G), a ∈ S
      simp [Ultrafilter.eventually_mul]
    have hlim' := hU x p hp (pure 1)
    rw [heq] at hlim
    rw [heq, funext (spectralFourier_dualVectorSpectralMeasure U x)] at hlim'
    have hzero := tendsto_nhds_unique hlim hlim'
    rw [ContinuousLinearMap.coe_coe, ← inner_conj_symm, hzero, map_zero]

end

end Mixing
end

/-! ## Mixing.FourierUniqueness -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/








/-! # Fourier uniqueness on the compact dual -/

section

open Filter MeasureTheory Set TopologicalSpace
open scoped ComplexConjugate ENNReal Pointwise Topology

namespace Mixing

variable {G : Type*} [Group G]

noncomputable section

/-- The dual evaluation functions are a multiplicative family of complex continuous functions. -/
def dualCharacters : G →* C(DiscreteDual G, ℂ) where
  toFun g := ⟨fun χ => (dualEvaluation g χ : ℂ), continuous_subtype_val.comp (dualEvaluation g).continuous⟩
  map_one' := by
    let _ : TopologicalSpace G := ⊥
    ext χ
    change ((χ 1 : Circle) : ℂ) = 1
    rw [map_one, Circle.coe_one]
  map_mul' a b := by
    let _ : TopologicalSpace G := ⊥
    ext χ
    change ((χ (a * b) : Circle) : ℂ) = ((χ a : Circle) : ℂ) * ((χ b : Circle) : ℂ)
    rw [map_mul, Circle.coe_mul]

theorem dualCharacters_star (g : G) : star (dualCharacters g) = dualCharacters g⁻¹ := by
  let _ : TopologicalSpace G := ⊥
  ext χ
  change star ((χ g : Circle) : ℂ) = ((χ g⁻¹ : Circle) : ℂ)
  rw [map_inv, Circle.coe_inv_eq_conj, Complex.star_def]

/-- Trigonometric polynomials are dense in the continuous functions on the
compact dual. -/
theorem denseRange_dualCharacterSpan :
    Dense (((Submodule.span ℂ (Set.range (dualCharacters (G := G)))) : Submodule ℂ
      C(DiscreteDual G, ℂ)) : Set C(DiscreteDual G, ℂ)) := by
  let S : StarSubalgebra ℂ C(DiscreteDual G, ℂ) :=
    StarAlgebra.adjoin ℂ (Set.range (dualCharacters (G := G)))
  have hspan : S.toSubalgebra.toSubmodule = Submodule.span ℂ (Set.range (dualCharacters (G := G))) := by
    unfold S
    rw [StarAlgebra.adjoin_eq_span]
    have hStar : star (Set.range (dualCharacters (G := G))) ⊆
        Set.range (dualCharacters (G := G)) := by
      intro f hf
      obtain ⟨g, hg⟩ := Set.mem_star.mp hf
      exact ⟨g⁻¹, by rw [← dualCharacters_star, hg, star_star]⟩
    rw [union_eq_left.mpr hStar]
    let M : Submonoid C(DiscreteDual G, ℂ) := MonoidHom.mrange (dualCharacters (G := G))
    change Submodule.span ℂ
      (↑(Submonoid.closure (M : Set C(DiscreteDual G, ℂ))) : Set C(DiscreteDual G, ℂ)) = _
    rw [Submonoid.closure_eq]
    rfl
  have hSep : S.SeparatesPoints := by
    let _ : TopologicalSpace G := ⊥
    intro χ ψ hne
    have h : ∃ g : G, dualEvaluation g χ ≠ dualEvaluation g ψ := by
      by_contra! hh
      exact hne (PontryaginDual.ext hh)
    obtain ⟨g, hg⟩ := h
    have hMem : dualCharacters g ∈ S := StarAlgebra.subset_adjoin ℂ _ (Set.mem_range_self g)
    refine ⟨dualCharacters g, ⟨dualCharacters g, hMem, rfl⟩, ?_⟩
    exact fun h => hg (Subtype.ext h)
  have hDense := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints S hSep
  rw [← hspan, dense_iff_closure_eq]
  exact congrArg (fun A : StarSubalgebra ℂ C(DiscreteDual G, ℂ) => (A : Set C(DiscreteDual G, ℂ))) hDense

/-- Integration against a finite measure as a bounded functional on continuous tests. -/
def integralContinuousDual (μ : Measure (DiscreteDual G)) [IsFiniteMeasure μ] :
    C(DiscreteDual G, ℂ) →L[ℂ] ℂ :=
  (L1.integralCLM' ℂ).comp (ContinuousMap.toLp 1 μ ℂ)

theorem integralContinuousDual_apply (μ : Measure (DiscreteDual G)) [IsFiniteMeasure μ]
    (f : C(DiscreteDual G, ℂ)) :
    integralContinuousDual μ f = ∫ χ, f χ ∂μ := by
  change L1.integralCLM' ℂ (ContinuousMap.toLp 1 μ ℂ f) = _
  rw [← L1.integral_eq', L1.integral_eq_integral]
  exact integral_congr_ae (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) μ f)

/-- Finite regular measures on the dual are determined by their Fourier coefficients. -/
theorem eq_of_spectralFourier_eq (μ ν : Measure (DiscreteDual G))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [μ.Regular] [ν.Regular]
    (h : ∀ g : G, spectralFourier μ g = spectralFourier ν g) : μ = ν := by
  let I := integralContinuousDual μ - integralContinuousDual ν
  have hLin : ∀ f : C(DiscreteDual G, ℂ), integralContinuousDual μ f = integralContinuousDual ν f := by
    intro f
    have hSub : Submodule.span ℂ (Set.range (dualCharacters (G := G))) ≤ I.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨g, rfl⟩
      change integralContinuousDual μ (dualCharacters g) - integralContinuousDual ν (dualCharacters g) = 0
      rw [sub_eq_zero, integralContinuousDual_apply, integralContinuousDual_apply]
      exact h g
    have hs : ((Submodule.span ℂ (Set.range (dualCharacters (G := G))) : Submodule ℂ
      C(DiscreteDual G, ℂ)) : Set C(DiscreteDual G, ℂ)) ⊆ (I.ker : Set C(DiscreteDual G, ℂ)) := hSub
    have hClosure := closure_minimal hs I.isClosed_ker
    have hMem : f ∈ I.ker :=
      hClosure ((denseRange_dualCharacterSpan (G := G)) f)
    exact sub_eq_zero.mp hMem
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  have h' := hLin (complexify f.toContinuousMap)
  rw [integralContinuousDual_apply, integralContinuousDual_apply] at h'
  change (∫ χ, (f χ : ℂ) ∂μ) = (∫ χ, (f χ : ℂ) ∂ν) at h'
  have hμ := integral_ofReal (𝕜 := ℂ) (μ := μ) (f := ⇑f)
  have hν := integral_ofReal (𝕜 := ℂ) (μ := ν) (f := ⇑f)
  exact Complex.ofReal_injective (hμ.symm.trans (h'.trans hν))

instance discreteDual_metrizableSpace [Countable G] : MetrizableSpace (DiscreteDual G) := by
  let e (χ : DiscreteDual G) (g : G) := dualEvaluation g χ
  have hc : Continuous e := continuous_pi fun g => (dualEvaluation g).continuous
  have hi : Function.Injective e := by
    let _ : TopologicalSpace G := ⊥
    intro χ ψ h
    exact PontryaginDual.ext (congr_fun h)
  exact (hc.isClosedEmbedding hi).isEmbedding.metrizableSpace

/-- Convolution multiplies Fourier coefficients on the compact dual. -/
theorem spectralFourier_mconv [Countable G] (μ ν : Measure (DiscreteDual G))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (g : G) :
    spectralFourier (μ ∗ₘ ν) g = spectralFourier μ g * spectralFourier ν g := by
  let _ : TopologicalSpace G := ⊥
  have h_eval : Measurable (fun χ : DiscreteDual G => (dualEvaluation g χ : ℂ)) :=
    (continuous_subtype_val.comp (dualEvaluation g).continuous).measurable
  unfold spectralFourier Measure.mconv
  rw [integral_map (continuous_mul.measurable.aemeasurable) h_eval.aestronglyMeasurable]
  change (∫ z : DiscreteDual G × DiscreteDual G, (dualEvaluation g (z.1 * z.2) : ℂ) ∂μ.prod ν) = _
  calc
    _ = ∫ z : DiscreteDual G × DiscreteDual G,
      (dualEvaluation g z.1 : ℂ) * (dualEvaluation g z.2 : ℂ) ∂μ.prod ν := by
      apply integral_congr_ae
      exact .of_forall fun z => by
        change ((z.1 g * z.2 g : Circle) : ℂ) = ((z.1 g : Circle) : ℂ) * ((z.2 g : Circle) : ℂ)
        exact Circle.coe_mul _ _
    _ = _ := integral_prod_mul (μ := μ) (ν := ν)
      (fun χ => (dualEvaluation g χ : ℂ)) (fun χ => (dualEvaluation g χ : ℂ))

/-- Equality (18)'s spectral consequence. If the diagonal matrix coefficient
of a vector is the product of two other diagonal coefficients, its spectral
measure is the convolution of the two spectral measures. -/
theorem dualVectorSpectralMeasure_eq_mconv_of_coefficients [Countable G] [IsMulCommutative G]
    {H₁ H₂ H₃ : Type*} [NormedAddCommGroup H₁] [NormedAddCommGroup H₂] [NormedAddCommGroup H₃]
    [InnerProductSpace ℂ H₁] [InnerProductSpace ℂ H₂] [InnerProductSpace ℂ H₃]
    [CompleteSpace H₁] [CompleteSpace H₂] [CompleteSpace H₃]
    (U₁ : G →* (H₁ ≃ₗᵢ[ℂ] H₁)) (U₂ : G →* (H₂ ≃ₗᵢ[ℂ] H₂)) (U₃ : G →* (H₃ ≃ₗᵢ[ℂ] H₃))
    (x₁ : H₁) (x₂ : H₂) (x₃ : H₃)
    (h : ∀ g : G, inner ℂ x₃ (U₃ g x₃) = inner ℂ x₁ (U₁ g x₁) * inner ℂ x₂ (U₂ g x₂)) :
    dualVectorSpectralMeasure U₃ x₃ = dualVectorSpectralMeasure U₁ x₁ ∗ₘ dualVectorSpectralMeasure U₂ x₂ := by
  let μ := dualVectorSpectralMeasure U₁ x₁
  let ν := dualVectorSpectralMeasure U₂ x₂
  have : IsFiniteMeasure (μ ∗ₘ ν) := Measure.isFiniteMeasure_map _ _
  apply eq_of_spectralFourier_eq
  intro g
  rw [spectralFourier_mconv, spectralFourier_dualVectorSpectralMeasure,
    spectralFourier_dualVectorSpectralMeasure, spectralFourier_dualVectorSpectralMeasure]
  exact h g

/-- An isometric intertwiner preserves vector spectral measures. -/
theorem dualVectorSpectralMeasure_eq_of_isometric_intertwiner [IsMulCommutative G]
    {H K : Type*} [NormedAddCommGroup H] [NormedAddCommGroup K]
    [InnerProductSpace ℂ H] [InnerProductSpace ℂ K] [CompleteSpace H] [CompleteSpace K]
    (U : G →* (H ≃ₗᵢ[ℂ] H)) (V : G →* (K ≃ₗᵢ[ℂ] K))
    (J : H →ₗᵢ[ℂ] K) (hJ : ∀ g x, J (U g x) = V g (J x)) (x : H) :
    dualVectorSpectralMeasure V (J x) = dualVectorSpectralMeasure U x := by
  apply eq_of_spectralFourier_eq
  intro g
  rw [spectralFourier_dualVectorSpectralMeasure, spectralFourier_dualVectorSpectralMeasure, ← hJ]
  exact J.inner_map_map _ _

end

end Mixing
end

/-! ## Mixing.SpectralMeasureClass -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/








/-! # Hilbert-space spectral criteria in the measure class -/

section

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace Mixing Topology

namespace Mixing

variable {G H : Type*} [Group G] [IsMulCommutative G] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

variable (U : G →* (H ≃ₗᵢ[ℂ] H))

/-- Vanishing of the weak ultrafilter coefficient persists after multiplying
the spectral Fourier integrand by an arbitrary integrable scalar weight. -/
theorem tendsto_weighted_spectralCoefficient_zero (x : H) (p : Ultrafilter G)
    (hx : ultrafilterOperator U p x = 0)
    (w : RepresentationSpectrum U → ℂ) (hw : Measurable w)
    (hInt : Integrable w (vectorSpectralMeasure U x)) :
    Tendsto (fun g => ∫ z, w z * spectralCoefficient U g z ∂vectorSpectralMeasure U x)
      (p : Filter G) (𝓝 0) := by
  let μ := vectorSpectralMeasure U x
  let A (n : ℕ) : Set (RepresentationSpectrum U) := {z | ‖w z‖ ≤ n}
  let wN (n : ℕ) := (A n).indicator w
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_le hw.norm measurable_const
  have hm (n : ℕ) : Measurable (wN n) := hw.indicator (hA n)
  have hBound (n : ℕ) (z : RepresentationSpectrum U) : ‖wN n z‖ ≤ n := by
    by_cases hz : z ∈ A n
    · change ‖(A n).indicator w z‖ ≤ n
      rw [Set.indicator_of_mem hz]
      exact hz
    · simp [wN, Set.indicator_of_notMem hz]
  have hiN (n : ℕ) : Integrable (wN n) μ :=
    Integrable.of_bound (hm n).aestronglyMeasurable n (.of_forall (hBound n))
  have hIntMul (g : G) (f : RepresentationSpectrum U → ℂ) (hf : Measurable f)
      (hi : Integrable f μ) : Integrable (fun z => f z * spectralCoefficient U g z) μ := by
    apply hi.norm.mono' (hf.mul (spectralCoefficient U g).continuous.measurable).aestronglyMeasurable
    exact .of_forall fun z => by
      rw [Pi.mul_apply, norm_mul, spectralCoefficient_apply, Circle.norm_coe, mul_one]
  have hCutLim (n : ℕ) : Tendsto (fun g => ∫ z, wN n z * spectralCoefficient U g z ∂μ)
      (p : Filter G) (𝓝 0) := by
    have hLp : MemLp (fun z => conj (wN n z)) 2 μ :=
      MemLp.of_bound (Complex.continuous_conj.measurable.comp (hm n)).aestronglyMeasurable n
        (.of_forall fun z => by simpa only [Complex.norm_conj] using hBound n z)
    let y := cyclicSpectralIsometry U x (hLp.toLp _)
    have hCoeff (g : G) : (∫ z, wN n z * spectralCoefficient U g z ∂μ) = ⟪y, U g x⟫_ℂ := by
      change _ = ⟪y, linearRepresentation U g x⟫_ℂ
      rw [← spectralCalculus_spectralCoefficient U g]
      change _ = ⟪cyclicSpectralIsometry U x (hLp.toLp _), spectralCalculus U (spectralCoefficient U g) x⟫_ℂ
      rw [inner_cyclicSpectralIsometry_spectralCalculus, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hLp.coeFn_toLp, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ
        (spectralCoefficient U g)] with z hz hz'
      rw [hz, hz', RCLike.inner_apply', starRingEnd_self_apply]
    have ht := tendsto_ultrafilterOperator_coeff U p y x
    rw [hx, inner_zero_right] at ht
    simpa only [hCoeff] using ht
  have hTail (n : ℕ) (z : RepresentationSpectrum U) : ‖w z - wN n z‖ ≤ ‖w z‖ := by
    by_cases hz : z ∈ A n
    · simp [wN, Set.indicator_of_mem hz]
    · simp [wN, Set.indicator_of_notMem hz]
  have hTailLim (z : RepresentationSpectrum U) : Tendsto (fun n => ‖w z - wN n z‖) atTop (𝓝 0) := by
    obtain ⟨N, hN⟩ := exists_nat_ge ‖w z‖
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    have hz : z ∈ A n := hN.trans (by exact_mod_cast hn)
    simp [wN, Set.indicator_of_mem hz]
  have hL1 : Tendsto (fun n => ∫ z, ‖w z - wN n z‖ ∂μ) atTop (𝓝 0) := by
    simpa only [Pi.sub_apply, integral_zero] using
      tendsto_integral_of_dominated_convergence (μ := μ) (fun z => ‖w z‖)
        (fun n => ((hw.sub (hm n)).norm).aestronglyMeasurable) hInt.norm
        (fun n => .of_forall fun z => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact hTail n z) (.of_forall hTailLim)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := (hL1.eventually_lt_const (half_pos hε)).exists
  filter_upwards [(hCutLim n).norm.eventually_lt_const (show ‖(0 : ℂ)‖ < ε / 2 by simpa using half_pos hε)]
    with g hg
  rw [dist_zero_right]
  have hErr : ‖(∫ z, w z * spectralCoefficient U g z ∂μ) -
      ∫ z, wN n z * spectralCoefficient U g z ∂μ‖ ≤ ∫ z, ‖w z - wN n z‖ ∂μ := by
    rw [← integral_sub' (hIntMul g w hw hInt) (hIntMul g (wN n) (hm n) (hiN n))]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    apply integral_congr_ae
    exact .of_forall fun z => by
      simp only [Pi.sub_apply]
      rw [← sub_mul, norm_mul, spectralCoefficient_apply, Circle.norm_coe, mul_one]
  let a := ∫ z, w z * spectralCoefficient U g z ∂μ
  let b := ∫ z, wN n z * spectralCoefficient U g z ∂μ
  have hTri : ‖a‖ ≤ ‖a - b‖ + ‖b‖ := by
    simpa only [sub_add_cancel] using norm_add_le (a - b) b
  have hTri' : ‖a‖ ≤ (∫ z, ‖w z - wN n z‖ ∂μ) + ‖b‖ :=
    hTri.trans (add_le_add hErr le_rfl)
  exact hTri'.trans_lt (by linarith [add_lt_add hn hg])

/-- Every finite positive measure absolutely continuous with respect to the
spectral measure of a vector in the ultrafilter kernel has a vanishing
Fourier transform along that ultrafilter. -/
theorem tendsto_spectralFourier_zero_of_ac (x : H) (p : Ultrafilter G)
    (hx : ultrafilterOperator U p x = 0) (ν : Measure (DiscreteDual G)) [IsFiniteMeasure ν]
    (hν : ν ≪ dualVectorSpectralMeasure U x) :
    Tendsto (spectralFourier ν) (p : Filter G) (𝓝 0) := by
  let σ := dualVectorSpectralMeasure U x
  let w (χ : DiscreteDual G) : ℂ := ((ν.rnDeriv σ χ).toReal : ℂ)
  have hw : Measurable w :=
    Complex.continuous_ofReal.measurable.comp ((Measure.measurable_rnDeriv _ _).ennreal_toReal)
  have hwi : Integrable w σ :=
    (Measure.integrable_toReal_rnDeriv (μ := ν) (ν := σ)).ofReal
  let f := spectralPointDual U
  have hf : Measurable f := (spectralPointDual_continuous U).measurable
  have hlim := tendsto_weighted_spectralCoefficient_zero U x p hx (w ∘ f) (hw.comp hf)
    (hwi.comp_measurable hf)
  refine hlim.congr' (.of_forall fun g => ?_)
  change (∫ z, w (f z) * spectralCoefficient U g z ∂vectorSpectralMeasure U x) =
    ∫ χ, (dualEvaluation g χ : ℂ) ∂ν
  have hIntegrand (z : RepresentationSpectrum U) :
      w (f z) * spectralCoefficient U g z = w (f z) * (dualEvaluation g (f z) : ℂ) := rfl
  simp_rw [hIntegrand]
  have hMeas : Measurable fun χ => w χ * (dualEvaluation g χ : ℂ) :=
    hw.mul (continuous_subtype_val.comp (dualEvaluation g).continuous).measurable
  calc
    _ = ∫ χ, w χ * (dualEvaluation g χ : ℂ) ∂σ :=
      (integral_map hf.aemeasurable hMeas.aestronglyMeasurable).symm
    _ = _ := integral_rnDeriv_smul hν

/-- A vector whose spectral measure dominates all vector spectral measures
represents the maximal spectral type. -/
def IsMaximalSpectralVector (x : H) : Prop :=
  ∀ y : H, dualVectorSpectralMeasure U y ≪ dualVectorSpectralMeasure U x

/-- The measure-class form of Theorem 6.1(ii) for finite positive measures.
The right side allows every measure dominated by the maximal spectral type,
which is stronger than testing only equivalent measures. -/
theorem theorem6_1_ii_positiveMeasureClass (P : Set (Ultrafilter G))
    (x : H) (hx : IsMaximalSpectralVector U x) :
    IsUMixing U P ↔
      ∀ (ν : Measure (DiscreteDual G)) [IsFiniteMeasure ν], ν ≪ dualVectorSpectralMeasure U x →
        ∀ p ∈ P, ∀ q : Ultrafilter G,
          Tendsto (spectralFourier ν) ((q * p : Ultrafilter G) : Filter G) (𝓝 0) := by
  constructor
  · intro h ν _ hν p hp q
    apply tendsto_spectralFourier_zero_of_ac U x (q * p) _ ν hν
    rw [ultrafilterOperator_mul, h p hp, mul_zero, zero_apply]
  · intro h
    apply (isUMixing_iff_all_vector_fourier_vanish U P).mpr
    intro y p hp q
    exact @h (dualVectorSpectralMeasure U y) _ (hx y) p hp q

/-- Theorem 6.1(ii) phrased using exactly the mutually absolutely continuous
finite positive representatives of the maximal spectral type. -/
theorem theorem6_1_ii_equivalent_positiveMeasureClass (P : Set (Ultrafilter G))
    (x : H) (hx : IsMaximalSpectralVector U x) :
    IsUMixing U P ↔
      ∀ (ν : Measure (DiscreteDual G)) [IsFiniteMeasure ν],
        ν ≪ dualVectorSpectralMeasure U x → dualVectorSpectralMeasure U x ≪ ν →
        ∀ p ∈ P, ∀ q : Ultrafilter G,
          Tendsto (spectralFourier ν) ((q * p : Ultrafilter G) : Filter G) (𝓝 0) := by
  constructor
  · intro h ν _ hν _
    have hm := (theorem6_1_ii_positiveMeasureClass U P x hx).mp h
    exact @hm ν _ hν
  · intro h
    apply (isUMixing_iff_all_vector_fourier_vanish U P).mpr
    intro y p hp q
    have hZero : ultrafilterOperator U p x = 0 := by
      let r := inverseUltrafilter p * p
      have hRefl := Measure.AbsolutelyContinuous.refl (dualVectorSpectralMeasure U x)
      have hFourier := @h (dualVectorSpectralMeasure U x) _ hRefl hRefl p hp (inverseUltrafilter p)
      rw [funext (spectralFourier_dualVectorSpectralMeasure U x)] at hFourier
      have he := tendsto_nhds_unique (tendsto_ultrafilterOperator_coeff U r x x) hFourier
      rw [show r = inverseUltrafilter p * p from rfl, ultrafilterOperator_mul,
        ultrafilterOperator_inverse] at he
      change ⟪x, (ultrafilterOperator U p).adjoint (ultrafilterOperator U p x)⟫_ℂ = 0 at he
      rw [ContinuousLinearMap.adjoint_inner_right] at he
      exact inner_self_eq_zero.mp he
    have hZero' : ultrafilterOperator U (q * p) x = 0 := by
      rw [ultrafilterOperator_mul]
      change ultrafilterOperator U q (ultrafilterOperator U p x) = _
      rw [hZero, map_zero]
    exact tendsto_spectralFourier_zero_of_ac U x (q * p) hZero' (dualVectorSpectralMeasure U y) (hx y)

/-- Theorem 6.1(iii). Every finite positive representative of the maximal
spectral type is Rajchman exactly when the representation is strongly mixing. -/
theorem theorem6_1_iii_equivalent_positiveMeasureClass
    (x : H) (hx : IsMaximalSpectralVector U x) :
    IsStronglyMixing U ↔
      ∀ (ν : Measure (DiscreteDual G)) [IsFiniteMeasure ν],
        ν ≪ dualVectorSpectralMeasure U x → dualVectorSpectralMeasure U x ≪ ν →
        Tendsto (spectralFourier ν) cofinite (𝓝 0) := by
  rw [isStronglyMixing_iff_isUMixing_free U, theorem6_1_ii_equivalent_positiveMeasureClass U _ x hx]
  constructor
  · intro h ν _ hν hν'
    apply (Filter.tendsto_iff_ultrafilter _ _ _).mpr
    intro p hp
    have hlim := @h ν _ hν hν' p hp (pure 1)
    have heq : (pure 1 : Ultrafilter G) * p = p := by
      apply Ultrafilter.coe_inj.mp
      ext S
      change (∀ᶠ a in ((pure 1 * p : Ultrafilter G) : Filter G), a ∈ S) ↔
        ∀ᶠ a in (p : Filter G), a ∈ S
      simp [Ultrafilter.eventually_mul]
    rwa [heq] at hlim
  · intro h ν _ hν hν' p hp q
    exact (@h ν _ hν hν').mono_left (mul_mem_freeUltrafilters (p := q) hp)

/-- Theorem 6.1(iv). Set the reference measure to Haar measure to obtain the
absolutely continuous spectral criterion. -/
theorem theorem6_1_iv_equivalent_positiveMeasureClass (reference : Measure (DiscreteDual G))
    (x : H) (hx : IsMaximalSpectralVector U x) :
    (∀ y : H, dualVectorSpectralMeasure U y ≪ reference) ↔
      ∀ (ν : Measure (DiscreteDual G)) [IsFiniteMeasure ν],
        ν ≪ dualVectorSpectralMeasure U x → dualVectorSpectralMeasure U x ≪ ν → ν ≪ reference := by
  constructor
  · intro h ν _ hν _
    exact hν.trans (h x)
  · intro h y
    let σ := dualVectorSpectralMeasure U x
    have hσ := @h σ _ (Measure.AbsolutelyContinuous.refl σ) (Measure.AbsolutelyContinuous.refl σ)
    exact (hx y).trans hσ

end Mixing
end

/-! ## Mixing.SpectralOrthogonality -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/






/-! # Orthogonality from mutually singular spectral measures -/

section

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace Topology

namespace Mixing

variable {G H : Type*} [Group G] [IsMulCommutative G] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

variable (U : G →* (H ≃ₗᵢ[ℂ] H))

theorem spectralCalculus_complexify_adjoint (f : C(RepresentationSpectrum U, ℝ)) :
    (spectralCalculus U (complexify f)).adjoint = spectralCalculus U (complexify f) := by
  change star (spectralCalculus U (complexify f)) = _
  rw [← map_star, complexify_star]

theorem norm_spectralCalculus_complexify_sq (x : H) (f : C(RepresentationSpectrum U, ℝ)) :
    ‖spectralCalculus U (complexify f) x‖ ^ 2 =
      ∫ z, (f z) ^ 2 ∂vectorSpectralMeasure U x := by
  have hMul : complexify (f ^ 2) = complexify f * complexify f := by
    ext z
    simp only [complexify_apply, ContinuousMap.mul_apply, pow_two, Complex.ofReal_mul]
  have h := integral_vectorSpectralMeasure_real U x (f ^ 2)
  rw [hMul, map_mul] at h
  change (∫ z, (f z) ^ 2 ∂vectorSpectralMeasure U x) =
    (⟪x, spectralCalculus U (complexify f) (spectralCalculus U (complexify f) x)⟫_ℂ).re at h
  let A := spectralCalculus U (complexify f)
  have hInner := A.adjoint_inner_right x (A x)
  rw [show A.adjoint = A from spectralCalculus_complexify_adjoint U f] at hInner
  have hNorm : (⟪A x, A x⟫_ℂ).re = ‖A x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  exact (h.trans ((congrArg Complex.re hInner).trans hNorm)).symm

theorem norm_spectralCalculus_complexify_lt_of_zero_on (x : H)
    (f : C(RepresentationSpectrum U, ℝ)) {K : Set (RepresentationSpectrum U)}
    (hK : MeasurableSet K) (hf : ∀ z, f z ∈ Icc (0 : ℝ) 1) (hfK : Set.EqOn f 0 K)
    {ε : ℝ} (hε : 0 < ε) (hMass : vectorSpectralMeasure U x Kᶜ < ENNReal.ofReal (ε ^ 2)) :
    ‖spectralCalculus U (complexify f) x‖ < ε := by
  let μ := vectorSpectralMeasure U x
  have hi : Integrable (fun z => (f z) ^ 2) μ :=
    (f.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi' : Integrable (Kᶜ.indicator fun _ => (1 : ℝ)) μ :=
    (integrable_const _).indicator hK.compl
  have hBound : (∫ z, (f z) ^ 2 ∂μ) ≤ μ.real Kᶜ := by
    calc
      _ ≤ ∫ z, Kᶜ.indicator (fun _ => (1 : ℝ)) z ∂μ := by
        apply integral_mono hi hi'
        intro z
        by_cases hz : z ∈ K
        · have h0 : f z = 0 := hfK hz
          simp [h0, hz]
        · rw [Set.indicator_of_mem (show z ∈ Kᶜ from hz)]
          nlinarith [(hf z).1, (hf z).2, mul_nonneg (hf z).1 (sub_nonneg.mpr (hf z).2)]
      _ = _ := by rw [integral_indicator hK.compl, setIntegral_const, smul_eq_mul, mul_one]
  have hlt : μ.real Kᶜ < ε ^ 2 := by
    have hh := (ENNReal.toReal_lt_toReal (measure_ne_top μ Kᶜ) ENNReal.ofReal_ne_top).mpr hMass
    rwa [ENNReal.toReal_ofReal (sq_nonneg ε)] at hh
  have hsq : ‖spectralCalculus U (complexify f) x‖ ^ 2 < ε ^ 2 :=
    (norm_spectralCalculus_complexify_sq U x f).trans_lt (hBound.trans_lt hlt)
  by_contra! h
  exact hsq.not_ge (pow_le_pow_left₀ hε.le h 2)

/-- The spectral orthogonality used in Theorem 6.2. The two vectors live in
the same representation, and singularity is tested on the common dual. -/
theorem inner_eq_zero_of_dualVectorSpectralMeasure_mutuallySingular (x y : H)
    (h : dualVectorSpectralMeasure U x ⟂ₘ dualVectorSpectralMeasure U y) : ⟪x, y⟫_ℂ = 0 := by
  obtain ⟨A, hA, hAx, hAy⟩ := h
  let z := spectralPointDual U
  let B := z ⁻¹' A
  let μ := vectorSpectralMeasure U x
  let ν := vectorSpectralMeasure U y
  have hz : Measurable z := (spectralPointDual_continuous U).measurable
  have hB : MeasurableSet B := hz hA
  have hBx : μ B = 0 := by
    rw [dualVectorSpectralMeasure, Measure.map_apply hz hA] at hAx
    exact hAx
  have hBy : ν Bᶜ = 0 := by
    rw [dualVectorSpectralMeasure, Measure.map_apply hz hA.compl] at hAy
    exact hAy
  by_contra hNonzero
  let ε := ‖⟪x, y⟫_ℂ‖ / (2 * (‖x‖ + ‖y‖ + 1))
  have hε : 0 < ε := div_pos (norm_pos_iff.mpr hNonzero) (by positivity)
  let δ := ENNReal.ofReal (ε ^ 2)
  have hδ : δ ≠ 0 := (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε)).ne'
  obtain ⟨K, hK, hKc, hμK⟩ := hB.compl.exists_isCompact_sdiff_lt (measure_ne_top μ Bᶜ) hδ
  obtain ⟨L, hL, hLc, hνL⟩ := hB.exists_isCompact_sdiff_lt (measure_ne_top ν B) hδ
  have hμ : μ Kᶜ < δ := by
    have hs : Kᶜ ⊆ (Bᶜ \ K) ∪ B := fun t ht => by
      by_cases hb : t ∈ B
      · exact Or.inr hb
      · exact Or.inl ⟨hb, ht⟩
    exact (measure_mono hs).trans_lt ((measure_union_le _ _).trans_lt (by rwa [hBx, add_zero]))
  have hν : ν Lᶜ < δ := by
    have hs : Lᶜ ⊆ (B \ L) ∪ Bᶜ := fun t ht => by
      by_cases hb : t ∈ B
      · exact Or.inl ⟨hb, ht⟩
      · exact Or.inr hb
    exact (measure_mono hs).trans_lt ((measure_union_le _ _).trans_lt (by rwa [hBy, add_zero]))
  have hSep : _root_.Disjoint L K := Set.disjoint_left.mpr fun t ht hk => hK hk (hL ht)
  obtain ⟨f, hfL, hfK, hf⟩ :=
    exists_continuous_zero_one_of_isClosed hLc.isClosed hKc.isClosed hSep
  let P := spectralCalculus U (complexify f)
  have hX : ‖x - P x‖ < ε := by
    have hf' (z : RepresentationSpectrum U) : (1 - f) z ∈ Icc (0 : ℝ) 1 := by
      change 0 ≤ 1 - f z ∧ 1 - f z ≤ 1
      exact ⟨sub_nonneg.mpr (hf z).2, by linarith [(hf z).1]⟩
    have hfK' : Set.EqOn ((1 : C(RepresentationSpectrum U, ℝ)) - f)
        (0 : C(RepresentationSpectrum U, ℝ)) K := by
      intro z hz
      change 1 - f z = 0
      rw [hfK hz]
      exact sub_self 1
    have hlt := norm_spectralCalculus_complexify_lt_of_zero_on U x (1 - f)
      hKc.isClosed.measurableSet hf' hfK' hε hμ
    have hComp : complexify (1 - f) = 1 - complexify f := by
      ext z
      change Complex.ofReal (1 - f z) = 1 - Complex.ofReal (f z)
      simp
    rw [hComp, map_sub, map_one, sub_apply, one_apply_eq_self] at hlt
    exact hlt
  have hY : ‖P y‖ < ε :=
    norm_spectralCalculus_complexify_lt_of_zero_on U y f hLc.isClosed.measurableSet hf hfL hε hν
  have hInner : ⟪x, y⟫_ℂ = ⟪x - P x, y⟫_ℂ + ⟪x, P y⟫_ℂ := by
    have hAdj : ⟪x, P y⟫_ℂ = ⟪P x, y⟫_ℂ := by
      have hi := P.adjoint_inner_right x y
      rw [show P.adjoint = P from spectralCalculus_complexify_adjoint U f] at hi
      exact hi
    rw [hAdj, inner_sub_left, sub_add_cancel]
  have hEstimate : ‖⟪x, y⟫_ℂ‖ ≤ ε * (‖x‖ + ‖y‖) := by
    calc
      _ ≤ ‖⟪x - P x, y⟫_ℂ‖ + ‖⟪x, P y⟫_ℂ‖ := hInner ▸ norm_add_le _ _
      _ ≤ ‖x - P x‖ * ‖y‖ + ‖x‖ * ‖P y‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
      _ ≤ ε * (‖x‖ + ‖y‖) := by
        nlinarith [mul_le_mul_of_nonneg_right hX.le (norm_nonneg y),
          mul_le_mul_of_nonneg_left hY.le (norm_nonneg x)]
  have hεEq : ε * (2 * (‖x‖ + ‖y‖ + 1)) = ‖⟪x, y⟫_ℂ‖ :=
    div_mul_cancel₀ _ (by positivity)
  have hProd : 0 ≤ ε * (‖x‖ + ‖y‖) := by positivity
  nlinarith only [hEstimate, hεEq, hε, hProd]

end Mixing
end

/-! ## Mixing.SpectralMeasureSubmodule -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/






/-! # Absolute continuity of vector spectral measures -/

section

open Filter MeasureTheory Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Topology

namespace Mixing

section RegularOrder

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- Order on finite regular measures can be tested by nonnegative continuous functions. -/
theorem measure_le_of_integral_nonnegative (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [μ.Regular] [ν.Regular]
    (h : ∀ f : C(X, ℝ), 0 ≤ f → ∫ x, f x ∂μ ≤ ∫ x, f x ∂ν) : μ ≤ ν := by
  refine Measure.le_iff.mpr fun A hA => ?_
  by_contra! hNot
  obtain ⟨K, hKA, hK, hKt⟩ := hA.exists_lt_isCompact_of_ne_top (measure_ne_top μ A) hNot
  obtain ⟨O, hKO, hO, hOt⟩ := K.exists_isOpen_lt_of_lt (μ K) ((measure_mono hKA).trans_lt hKt)
  obtain ⟨f, hf1, _, hf2, hf3⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK hO hKO
  have hLow (x : X) : K.indicator (fun _ => (1 : ℝ)) x ≤ f x := by
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx, hf1 hx]
      exact le_rfl
    · rw [Set.indicator_of_notMem hx]
      exact (hf3 x).1
  have hHigh (x : X) : f x ≤ O.indicator (fun _ => (1 : ℝ)) x := by
    by_cases hx : x ∈ O
    · rw [Set.indicator_of_mem hx]
      exact (hf3 x).2
    · rw [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport (fun h => hx (hf2 h))]
  have hiμ : Integrable (⇑f) μ :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiν : Integrable (⇑f) ν :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hReal : μ.real K ≤ ν.real O := calc
    _ = ∫ x, K.indicator (fun _ => (1 : ℝ)) x ∂μ := (integral_indicator_one hK.measurableSet).symm
    _ ≤ ∫ x, f x ∂μ := integral_mono ((integrable_const _).indicator hK.measurableSet) hiμ hLow
    _ ≤ ∫ x, f x ∂ν := h f (fun x => (hf3 x).1)
    _ ≤ ∫ x, O.indicator (fun _ => (1 : ℝ)) x ∂ν :=
      integral_mono hiν ((integrable_const _).indicator hO.measurableSet) hHigh
    _ = _ := integral_indicator_one hO.measurableSet
  exact hOt.not_ge ((ENNReal.toReal_le_toReal (measure_ne_top μ K) (measure_ne_top ν O)).mp hReal)

end RegularOrder

variable {G H : Type*} [Group G] [IsMulCommutative G] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

variable (U : G →* (H ≃ₗᵢ[ℂ] H))

/-- The integral of a nonnegative continuous spectral test is the squared norm of its
square-root multiplier on the vector. -/
theorem integral_vectorSpectralMeasure_eq_sqrt_norm (x : H)
    (f : C(RepresentationSpectrum U, ℝ)) (hf : 0 ≤ f) :
    (∫ z, f z ∂vectorSpectralMeasure U x) =
      ‖spectralCalculus U (complexify
        ⟨fun z => Real.sqrt (f z), Real.continuous_sqrt.comp f.continuous⟩) x‖ ^ 2 := by
  rw [norm_spectralCalculus_complexify_sq]
  apply integral_congr_ae
  exact .of_forall fun z => (Real.sq_sqrt (hf z)).symm

set_option maxHeartbeats 1200000 in
theorem vectorSpectralMeasure_add_le (x y : H) :
    vectorSpectralMeasure U (x + y) ≤ (2 : ℝ≥0∞) • (vectorSpectralMeasure U x + vectorSpectralMeasure U y) := by
  let μ := vectorSpectralMeasure U x + vectorSpectralMeasure U y
  have : IsFiniteMeasure ((2 : ℝ≥0∞) • μ) := by
    constructor
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (by simp) (measure_lt_top μ _)
  apply measure_le_of_integral_nonnegative
  intro f hf
  rw [integral_smul_measure, integral_add_measure]
  · rw [integral_vectorSpectralMeasure_eq_sqrt_norm U (x + y) f hf,
      integral_vectorSpectralMeasure_eq_sqrt_norm U x f hf,
      integral_vectorSpectralMeasure_eq_sqrt_norm U y f hf]
    simp only [map_add, ENNReal.toReal_ofNat, smul_eq_mul]
    let A := spectralCalculus U (complexify ⟨fun z => Real.sqrt (f z), Real.continuous_sqrt.comp f.continuous⟩)
    change ‖A x + A y‖ ^ 2 ≤ 2 * (‖A x‖ ^ 2 + ‖A y‖ ^ 2)
    have hTri := norm_add_le (A x) (A y)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hTri 2
    nlinarith only [hsq, sq_nonneg (‖A x‖ - ‖A y‖)]
  all_goals exact f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem dualVectorSpectralMeasure_add_le (x y : H) :
    dualVectorSpectralMeasure U (x + y) ≤
      (2 : ℝ≥0∞) • (dualVectorSpectralMeasure U x + dualVectorSpectralMeasure U y) := by
  have hf := (spectralPointDual_continuous U).measurable
  have hm := Measure.map_mono (vectorSpectralMeasure_add_le U x y) hf
  rw [Measure.map_smul (2 : ℝ≥0∞) hf.aemeasurable, Measure.map_add _ _ hf] at hm
  exact hm

theorem dualVectorSpectralMeasure_univ (x : H) :
    dualVectorSpectralMeasure U x Set.univ = ENNReal.ofReal (‖x‖ ^ 2) := by
  unfold dualVectorSpectralMeasure
  rw [Measure.map_apply (spectralPointDual_continuous U).measurable MeasurableSet.univ, preimage_univ]
  conv_rhs => rw [← vectorSpectralMeasure_mass U x, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem dualVectorSpectralMeasure_map_unitary (g : G) (x : H) :
    dualVectorSpectralMeasure U (U g x) = dualVectorSpectralMeasure U x := by
  apply eq_of_spectralFourier_eq
  intro a
  rw [spectralFourier_dualVectorSpectralMeasure, spectralFourier_dualVectorSpectralMeasure]
  have hComm : U a (U g x) = U g (U a x) := by
    change (U a * U g) x = (U g * U a) x
    rw [← map_mul, ← map_mul, mul_comm' a g]
  rw [hComm, (U g).inner_map_map]

theorem dualVectorSpectralMeasure_smul (c : ℂ) (x : H) :
    dualVectorSpectralMeasure U (c • x) = ENNReal.ofReal (‖c‖ ^ 2) • dualVectorSpectralMeasure U x := by
  let μ := dualVectorSpectralMeasure U x
  have : IsFiniteMeasure (ENNReal.ofReal (‖c‖ ^ 2) • μ) := by
    constructor
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ _)
  apply eq_of_spectralFourier_eq
  intro g
  rw [spectralFourier_dualVectorSpectralMeasure, (U g).map_smul, inner_smul_left, inner_smul_right]
  unfold spectralFourier
  rw [integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg _)]
  change star c * (c * ⟪x, U g x⟫_ℂ) =
    Complex.ofReal (‖c‖ ^ 2) * ∫ χ, (dualEvaluation g χ : ℂ) ∂μ
  rw [← mul_assoc, Complex.star_def, mul_comm (conj c) c, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact congrArg (Complex.ofReal (‖c‖ ^ 2) * ·) (spectralFourier_dualVectorSpectralMeasure U x g).symm

/-- The vectors whose spectral measure is absolutely continuous with respect
to a given measure form an invariant linear subspace. -/
noncomputable def spectralAbsoluteContinuousSubmodule (μ : Measure (DiscreteDual G)) : Submodule ℂ H where
  carrier := {x | dualVectorSpectralMeasure U x ≪ μ}
  zero_mem' := fun A _ => measure_mono_null (Set.subset_univ A) (by simp [dualVectorSpectralMeasure_univ])
  add_mem' := fun {x y} hx hy A hA => by
    apply le_antisymm ((dualVectorSpectralMeasure_add_le U x y) A |>.trans_eq ?_) bot_le
    simp only [Measure.smul_apply, Measure.add_apply, hx hA, hy hA, add_zero, smul_zero, bot_eq_zero]
  smul_mem' := fun c {x} hx A hA => by
    simp only [dualVectorSpectralMeasure_smul, Measure.smul_apply, hx hA, smul_zero]

theorem spectralAbsoluteContinuousSubmodule_invariant
    (μ : Measure (DiscreteDual G)) (g : G) (x : H)
    (hx : x ∈ spectralAbsoluteContinuousSubmodule U μ) :
    U g x ∈ spectralAbsoluteContinuousSubmodule U μ := by
  change dualVectorSpectralMeasure U (U g x) ≪ μ
  rw [dualVectorSpectralMeasure_map_unitary]
  exact hx

theorem spectralAbsoluteContinuousSubmodule_isClosed (μ : Measure (DiscreteDual G)) :
    IsClosed (spectralAbsoluteContinuousSubmodule U μ : Set H) := by
  apply isClosed_of_closure_subset
  intro x hx
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hx
  intro A hA
  have hbound (n : ℕ) : dualVectorSpectralMeasure U x A ≤
      (2 : ℝ≥0∞) * ENNReal.ofReal (‖x - u n‖ ^ 2) := by
    have h := (dualVectorSpectralMeasure_add_le U (u n) (x - u n)) A
    rw [show u n + (x - u n) = x by abel, Measure.smul_apply, Measure.add_apply,
      (hu n : dualVectorSpectralMeasure U (u n) ≪ μ) hA, zero_add, smul_eq_mul] at h
    refine h.trans ?_
    gcongr
    exact (measure_mono (Set.subset_univ A)).trans_eq (dualVectorSpectralMeasure_univ U (x - u n))
  have h := (tendsto_const_nhds (x := x)).sub hlim
  rw [sub_self] at h
  have hh : Tendsto (fun n => (2 : ℝ≥0∞) * ENNReal.ofReal (‖x - u n‖ ^ 2)) atTop (𝓝 0) := by
    have h0 := (ENNReal.continuous_ofReal.tendsto _).comp (h.norm.pow 2)
    rw [norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero] at h0
    simpa only [Function.comp_def, mul_zero] using
      ENNReal.Tendsto.const_mul (a := 2) h0 (Or.inr ENNReal.ofNat_ne_top)
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hh hbound) bot_le

end Mixing
end

/-! ## Mixing.MaximalSpectralVector -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/





/-! # A maximal spectral vector for a separable representation -/

section

open Filter MeasureTheory Set TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace Topology

namespace Mixing

variable {G H : Type*} [Group G] [IsMulCommutative G] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

noncomputable section

variable (U : G →* (H ≃ₗᵢ[ℂ] H))

def IsInvariantSubmodule (K : Submodule ℂ H) : Prop :=
  ∀ g : G, ∀ x ∈ K, U g x ∈ K

omit [IsMulCommutative G] [CompleteSpace H] in
theorem IsInvariantSubmodule.sup {U : G →* (H ≃ₗᵢ[ℂ] H)} {K L : Submodule ℂ H}
    (hK : IsInvariantSubmodule U K) (hL : IsInvariantSubmodule U L) :
    IsInvariantSubmodule U (K ⊔ L) := by
  intro g x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨U g a, hK g a ha, U g b, hL g b hb, rfl⟩

omit [IsMulCommutative G] [CompleteSpace H] in
theorem IsInvariantSubmodule.closure {U : G →* (H ≃ₗᵢ[ℂ] H)} {K : Submodule ℂ H}
    (hK : IsInvariantSubmodule U K) : IsInvariantSubmodule U K.topologicalClosure := by
  intro g x hx
  have hImage : U g '' (K : Set H) ⊆ K := by
    rintro _ ⟨a, ha, rfl⟩
    exact hK g a ha
  exact closure_mono hImage (image_closure_subset_closure_image (U g).continuous ⟨x, hx, rfl⟩)

omit [IsMulCommutative G] [CompleteSpace H] in
theorem IsInvariantSubmodule.orthogonal {U : G →* (H ≃ₗᵢ[ℂ] H)} {K : Submodule ℂ H}
    (hK : IsInvariantSubmodule U K) : IsInvariantSubmodule U Kᗮ := by
  intro g x hx
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro y hy
  have hg : U g (U g⁻¹ y) = y := by
    change (U g * U g⁻¹) y = y
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  calc
    ⟪y, U g x⟫_ℂ = ⟪U g (U g⁻¹ y), U g x⟫_ℂ := by rw [hg]
    _ = ⟪U g⁻¹ y, x⟫_ℂ := (U g).inner_map_map _ _
    _ = 0 := hx _ (hK g⁻¹ y hy)

/-- The closed subspace generated by one orbit. -/
def cyclicClosedSubmodule (x : H) : ClosedSubmodule ℂ H :=
  (Submodule.span ℂ (Set.range fun g : G => U g x)).closure

omit [IsMulCommutative G] [CompleteSpace H] in
theorem mem_cyclicClosedSubmodule (x : H) : x ∈ cyclicClosedSubmodule U x := by
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  refine ⟨1, ?_⟩
  change U 1 x = x
  rw [map_one]
  rfl

omit [IsMulCommutative G] [CompleteSpace H] in
theorem cyclicClosedSubmodule_le (x : H) (K : ClosedSubmodule ℂ H) (hK : IsInvariantSubmodule U K)
    (hx : x ∈ K) : cyclicClosedSubmodule U x ≤ K := by
  change (Submodule.span ℂ (Set.range fun g : G => U g x)).closure ≤ K
  rw [Submodule.closure_le, Submodule.span_le]
  rintro _ ⟨g, rfl⟩
  exact hK g x hx

omit [IsMulCommutative G] [CompleteSpace H] in
theorem cyclicClosedSubmodule_invariant (x : H) : IsInvariantSubmodule U (cyclicClosedSubmodule U x) := by
  apply IsInvariantSubmodule.closure
  intro g y hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, rfl⟩ := hy
    apply Submodule.subset_span
    refine ⟨g * a, ?_⟩
    change U (g * a) x = U g (U a x)
    rw [map_mul]
    rfl
  | zero => simp
  | add y z _ _ hy hz => exact map_add (U g) y z ▸ Submodule.add_mem _ hy hz
  | smul c y _ hy => exact map_smul (U g) c y ▸ Submodule.smul_mem _ c hy

omit [IsMulCommutative G] [CompleteSpace H] in
theorem isInvariantSubmodule_closedSup (K L : ClosedSubmodule ℂ H)
    (hK : IsInvariantSubmodule U K) (hL : IsInvariantSubmodule U L) :
    IsInvariantSubmodule U (K ⊔ L : ClosedSubmodule ℂ H).toSubmodule := by
  rw [ClosedSubmodule.toSubmodule_sup]
  exact (hK.sup hL).closure

/-- Orthogonal projection onto an invariant closed subspace can only decrease a
vector spectral measure. -/
theorem dualVectorSpectralMeasure_starProjection_le (K : ClosedSubmodule ℂ H)
    (hK : IsInvariantSubmodule U K) (x : H) :
    dualVectorSpectralMeasure U (K.toSubmodule.starProjection x) ≤ dualVectorSpectralMeasure U x := by
  let y := K.toSubmodule.starProjection x
  let z := x - y
  have hy : y ∈ K := Submodule.starProjection_apply_mem _ _
  have hz : z ∈ K.toSubmoduleᗮ := Submodule.sub_starProjection_mem_orthogonal _
  have he : x = y + z := by dsimp [z]; abel
  have hμ : dualVectorSpectralMeasure U x =
      dualVectorSpectralMeasure U y + dualVectorSpectralMeasure U z := by
    apply eq_of_spectralFourier_eq
    intro g
    have hiY : Integrable (fun χ => (dualEvaluation g χ : ℂ)) (dualVectorSpectralMeasure U y) :=
      (continuous_subtype_val.comp (dualEvaluation g).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hiZ : Integrable (fun χ => (dualEvaluation g χ : ℂ)) (dualVectorSpectralMeasure U z) :=
      (continuous_subtype_val.comp (dualEvaluation g).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hAdd : spectralFourier (dualVectorSpectralMeasure U y + dualVectorSpectralMeasure U z) g =
        spectralFourier (dualVectorSpectralMeasure U y) g + spectralFourier (dualVectorSpectralMeasure U z) g :=
      integral_add_measure hiY hiZ
    rw [hAdd, spectralFourier_dualVectorSpectralMeasure, spectralFourier_dualVectorSpectralMeasure,
      spectralFourier_dualVectorSpectralMeasure]
    have hOrth₁ : ⟪y, U g z⟫_ℂ = 0 := by
      have hh := hK.orthogonal g z hz
      rw [Submodule.mem_orthogonal] at hh
      exact hh y hy
    have hOrth₂ : ⟪z, U g y⟫_ℂ = 0 := by
      have hh := hz
      rw [Submodule.mem_orthogonal] at hh
      rw [← inner_conj_symm, hh _ (hK g y hy), map_zero]
    rw [he, map_add, inner_add_left, inner_add_right, inner_add_right, hOrth₁, hOrth₂, add_zero, zero_add]
  change dualVectorSpectralMeasure U y ≤ _
  rw [hμ]
  exact le_add_of_nonneg_right bot_le

/-- Start at zero and adjoin the cyclic orbit of each orthogonal residual in turn. -/
def partialCyclicSubmodule (v : ℕ → H) : ℕ → ClosedSubmodule ℂ H
  | 0 => ⊥
  | n + 1 =>
    let W := partialCyclicSubmodule v n
    W ⊔ cyclicClosedSubmodule U (v n - W.toSubmodule.starProjection (v n))

def orthogonalCyclicResidual (v : ℕ → H) (n : ℕ) : H :=
  v n - (partialCyclicSubmodule U v n).toSubmodule.starProjection (v n)

omit [IsMulCommutative G] in
theorem partialCyclicSubmodule_succ (v : ℕ → H) (n : ℕ) :
    partialCyclicSubmodule U v (n + 1) =
      partialCyclicSubmodule U v n ⊔ cyclicClosedSubmodule U (orthogonalCyclicResidual U v n) := rfl

omit [IsMulCommutative G] in
theorem partialCyclicSubmodule_monotone (v : ℕ → H) :
    Monotone (partialCyclicSubmodule U v) :=
  monotone_nat_of_le_succ fun n => partialCyclicSubmodule_succ U v n ▸ le_sup_left

omit [IsMulCommutative G] in
theorem partialCyclicSubmodule_invariant (v : ℕ → H) (n : ℕ) :
    IsInvariantSubmodule U (partialCyclicSubmodule U v n) := by
  induction n with
  | zero =>
    intro g x hx
    have hx' : x = 0 := hx
    simp [hx']
  | succ n ih =>
    rw [partialCyclicSubmodule_succ]
    exact isInvariantSubmodule_closedSup U _ _ ih (cyclicClosedSubmodule_invariant U _)

omit [IsMulCommutative G] in
theorem orthogonalCyclicResidual_mem_orthogonal (v : ℕ → H) (n : ℕ) :
    orthogonalCyclicResidual U v n ∈ (partialCyclicSubmodule U v n).toSubmoduleᗮ :=
  Submodule.sub_starProjection_mem_orthogonal _

omit [IsMulCommutative G] in
theorem cyclicClosedSubmodule_residual_le_orthogonal (v : ℕ → H) (n : ℕ) :
    (cyclicClosedSubmodule U (orthogonalCyclicResidual U v n)).toSubmodule ≤
      (partialCyclicSubmodule U v n).toSubmoduleᗮ := by
  let W : ClosedSubmodule ℂ H := ⟨(partialCyclicSubmodule U v n).toSubmoduleᗮ,
    Submodule.isClosed_orthogonal _⟩
  exact cyclicClosedSubmodule_le U _ W (partialCyclicSubmodule_invariant U v n).orthogonal
    (orthogonalCyclicResidual_mem_orthogonal U v n)

omit [IsMulCommutative G] in
theorem orthogonalCyclicResidual_orthogonal_to_other (v : ℕ → H) {n m : ℕ} (h : n ≠ m) :
    orthogonalCyclicResidual U v m ∈
      (cyclicClosedSubmodule U (orthogonalCyclicResidual U v n)).toSubmoduleᗮ := by
  have hBefore (i j : ℕ) (hij : i < j) :
      cyclicClosedSubmodule U (orthogonalCyclicResidual U v i) ≤ partialCyclicSubmodule U v j :=
    (show cyclicClosedSubmodule U (orthogonalCyclicResidual U v i) ≤ partialCyclicSubmodule U v (i + 1) by
      rw [partialCyclicSubmodule_succ]
      exact le_sup_right).trans (partialCyclicSubmodule_monotone U v (Nat.succ_le_of_lt hij))
  rcases lt_or_gt_of_ne h with hnm | hmn
  · exact Submodule.orthogonal_le (hBefore n m hnm) (orthogonalCyclicResidual_mem_orthogonal U v m)
  · rw [Submodule.mem_orthogonal]
    intro x hx
    have hx' := cyclicClosedSubmodule_residual_le_orthogonal U v n hx
    have hy := hBefore m n hmn (mem_cyclicClosedSubmodule U (orthogonalCyclicResidual U v m))
    rw [Submodule.mem_orthogonal] at hx'
    rw [← inner_conj_symm, hx' _ hy, map_zero]

/-- A geometrically weighted sum of the normalized orthogonal residuals has
each residual as a nonzero scalar multiple of one of its invariant projections. -/
theorem exists_vector_dominating_residual_measures (v : ℕ → H) :
    ∃ x : H, ∀ n, dualVectorSpectralMeasure U (orthogonalCyclicResidual U v n) ≪
      dualVectorSpectralMeasure U x := by
  let r := orthogonalCyclicResidual U v
  let c (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n / (‖r n‖ + 1)
  have hc (n : ℕ) : 0 < c n := by
    positivity
  let f (n : ℕ) : H := (c n : ℂ) • r n
  have hSumm : Summable f := by
    apply Summable.of_norm_bounded (g := fun n => (1 / 2 : ℝ) ^ n) (summable_geometric_of_lt_one
      (by norm_num) (by norm_num))
    intro n
    change ‖(c n : ℂ) • r n‖ ≤ _
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hc n).le]
    change ((1 / 2 : ℝ) ^ n / (‖r n‖ + 1)) * ‖r n‖ ≤ _
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [pow_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)) n]
  let x := ∑' n, f n
  refine ⟨x, fun n => ?_⟩
  let K := cyclicClosedSubmodule U (r n)
  let P := K.toSubmodule.starProjection
  have hP : P x = f n := by
    have hProj (m : ℕ) (hm : m ≠ n) : P (f m) = 0 := by
      change P ((c m : ℂ) • r m) = 0
      rw [map_smul]
      have hO := orthogonalCyclicResidual_orthogonal_to_other U v (Ne.symm hm)
      have hz : P (r m) = 0 := (Submodule.starProjection_apply_eq_zero_iff K.toSubmodule).mpr hO
      rw [hz, smul_zero]
    change P (∑' m, f m) = _
    rw [P.map_tsum hSumm, tsum_eq_single n hProj]
    apply Submodule.starProjection_eq_self_iff.mpr
    exact K.smul_mem _ (mem_cyclicClosedSubmodule U (r n))
  have hLe := dualVectorSpectralMeasure_starProjection_le U K (cyclicClosedSubmodule_invariant U _) x
  rw [show K.toSubmodule.starProjection x = f n from hP,
    show f n = (c n : ℂ) • r n from rfl, dualVectorSpectralMeasure_smul] at hLe
  intro A hA
  have h := hLe A
  rw [hA, Measure.smul_apply, smul_eq_mul] at h
  have hPos : 0 < ENNReal.ofReal (‖(c n : ℂ)‖ ^ 2) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (hc n).le]
    exact ENNReal.ofReal_pos.mpr (sq_pos_of_pos (hc n))
  exact (mul_eq_zero.mp (le_antisymm h bot_le)).resolve_left hPos.ne'

/-- Existence of the dominating vector used to define a maximal spectral type
in §2.3. The dense sequence itself need not consist of cyclically orthogonal
vectors; their orthogonal residuals provide the required decomposition. -/
theorem exists_isMaximalSpectralVector [SeparableSpace H] :
    ∃ x : H, IsMaximalSpectralVector U x := by
  obtain ⟨v, hv⟩ := exists_dense_seq H
  obtain ⟨x, hx⟩ := exists_vector_dominating_residual_measures U v
  refine ⟨x, fun y => ?_⟩
  let D := spectralAbsoluteContinuousSubmodule U (dualVectorSpectralMeasure U x)
  have hD : IsClosed (D : Set H) := spectralAbsoluteContinuousSubmodule_isClosed U _
  let D' : ClosedSubmodule ℂ H := ⟨D, hD⟩
  have hInv : IsInvariantSubmodule U D := spectralAbsoluteContinuousSubmodule_invariant U _
  have hLe (n : ℕ) : partialCyclicSubmodule U v n ≤ D' := by
    induction n with
    | zero => exact bot_le
    | succ n ih =>
      rw [partialCyclicSubmodule_succ]
      exact sup_le ih (cyclicClosedSubmodule_le U _ D' hInv (hx n))
  have hRange : Set.range v ⊆ D := by
    rintro _ ⟨n, rfl⟩
    have hp : (partialCyclicSubmodule U v n).toSubmodule.starProjection (v n) ∈ D :=
      hLe n (Submodule.starProjection_apply_mem _ _)
    have hsum := D.add_mem hp (show orthogonalCyclicResidual U v n ∈ D from hx n)
    change (partialCyclicSubmodule U v n).toSubmodule.starProjection (v n) +
      (v n - (partialCyclicSubmodule U v n).toSubmodule.starProjection (v n)) ∈ D at hsum
    rwa [add_sub_cancel] at hsum
  have hy : y ∈ D := closure_minimal hRange hD (hv y)
  exact hy

end

end Mixing
end

/-! ## Mixing.CyclicIntertwiner -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/







/-! # A cyclic intertwiner from matching matrix coefficients -/

section

open scoped InnerProductSpace Topology

namespace Mixing

variable {G H K : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] in
private theorem orbit_inner_eq_diagonal (U : G →* (H ≃ₗᵢ[ℂ] H)) (x : H) (i j : G) :
    ⟪U i x, U j x⟫_ℂ = ⟪x, U (i⁻¹ * j) x⟫_ℂ := by
  calc
    _ = ⟪U i⁻¹ (U i x), U i⁻¹ (U j x)⟫_ℂ := ((U i⁻¹).inner_map_map _ _).symm
    _ = _ := by
      change ⟪(U i⁻¹ * U i) x, (U i⁻¹ * U j) x⟫_ℂ = _
      rw [← map_mul, ← map_mul, inv_mul_cancel, map_one]
      rfl

omit [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] in
private theorem orbit_linearCombination_shift (U : G →* (H ≃ₗᵢ[ℂ] H)) (x : H)
    (g : G) (a : G →₀ ℂ) :
    Finsupp.linearCombination ℂ (fun j ↦ U j x) (Finsupp.mapDomain (fun j ↦ g * j) a) =
      U g (Finsupp.linearCombination ℂ (fun j ↦ U j x) a) := by
  classical
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [Finsupp.mapDomain_add, ha, hb]
  | single j c =>
    rw [Finsupp.mapDomain_single, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, map_smul, map_mul]
    rfl

/-- The cyclic space of `y` embeds isometrically in the other representation
when its generator has the same diagonal matrix coefficients as `x`. -/
theorem exists_cyclicIntertwiningIsometry_of_equal_diagonal_coefficients
    (U : G →* (H ≃ₗᵢ[ℂ] H)) (V : G →* (K ≃ₗᵢ[ℂ] K))
    (x : H) (y : K)
    (h : ∀ g, ⟪x, U g x⟫_ℂ = ⟪y, V g y⟫_ℂ) :
      ∃ J : (cyclicClosedSubmodule V y).toSubmodule →ₗᵢ[ℂ] H,
        Intertwines (unitarySubmoduleAction V _ (cyclicClosedSubmodule_invariant V y))
          U J.toContinuousLinearMap ∧ J ⟨y, mem_cyclicClosedSubmodule V y⟩ = x := by
  let A := Finsupp.linearCombination ℂ (fun g ↦ V g y)
  let B := Finsupp.linearCombination ℂ (fun g ↦ U g x)
  let W := (cyclicClosedSubmodule V y).toSubmodule
  have hWA : W = A.range.topologicalClosure := by
    change (Submodule.span ℂ (Set.range (fun g ↦ V g y))).topologicalClosure = _
    rw [show A.range = _ from Finsupp.range_linearCombination ℂ]
  let e : (G →₀ ℂ) →ₗ[ℂ] W := A.codRestrict W
    (fun a ↦ hWA.symm ▸ A.range.le_topologicalClosure (LinearMap.mem_range_self A a))
  have hWclosed : IsClosed (W : Set K) := (cyclicClosedSubmodule V y).isClosed
  let _ : CompleteSpace W := hWclosed.completeSpace_coe
  have heDense : DenseRange e := by
    intro v
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hv : (v : K) ∈ closure (A.range : Set K) := by
      rw [← Submodule.topologicalClosure_coe, ← hWA]
      exact v.property
    obtain ⟨a, ha, hv⟩ := Metric.mem_closure_iff.mp hv ε hε
    obtain ⟨c, rfl⟩ := ha
    exact ⟨e c, ⟨c, rfl⟩, hv⟩
  have hnorm (a : G →₀ ℂ) : ‖B a‖ = ‖e a‖ := by
    change ‖B a‖ = ‖A a‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    congr 1
    simp only [A, B, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner,
      inner_sum, inner_smul_left, inner_smul_right, orbit_inner_eq_diagonal, h]
  let J := B.extendOfIsometry heDense hnorm
  have hJ (a : G →₀ ℂ) : J (e a) = B a := LinearMap.extendOfIsometry_eq _ _ _ a
  have hW : IsInvariantSubmodule V W := cyclicClosedSubmodule_invariant V y
  let Vw := unitarySubmoduleAction V W hW
  have hJV : Intertwines Vw U J.toContinuousLinearMap := by
    intro g w
    have he (a : G →₀ ℂ) :
        Vw g (e a) = e (Finsupp.mapDomain (fun j ↦ g * j) a) := by
      apply Subtype.ext
      change V g (A a) = A (Finsupp.mapDomain (fun j ↦ g * j) a)
      exact (orbit_linearCombination_shift V y g a).symm
    have hEq : (fun z ↦ J (Vw g z)) ∘ e = (fun z ↦ U g (J z)) ∘ e := by
      funext a
      change J (Vw g (e a)) = U g (J (e a))
      rw [he, hJ, hJ]
      exact orbit_linearCombination_shift U x g a
    exact congrFun (heDense.equalizer (J.continuous.comp (Vw g).continuous)
      ((U g).continuous.comp J.continuous) hEq) w
  refine ⟨J, hJV, ?_⟩
  have heOne : (⟨y, mem_cyclicClosedSubmodule V y⟩ : W) = e (Finsupp.single 1 1) := by
    apply Subtype.ext
    change y = A (Finsupp.single 1 1)
    simp [A, Finsupp.linearCombination_single]
  rw [heOne, hJ]
  simp [B, Finsupp.linearCombination_single]

/-- Matching diagonal coefficients of nonzero generators give a nonzero
bounded intertwiner between the ambient representations. -/
theorem not_spectrallyDisjoint_of_equal_diagonal_coefficients
    (U : G →* (H ≃ₗᵢ[ℂ] H)) (V : G →* (K ≃ₗᵢ[ℂ] K))
    (x : H) (y : K) (hx : x ≠ 0)
    (h : ∀ g, ⟪x, U g x⟫_ℂ = ⟪y, V g y⟫_ℂ) :
      ¬ SpectrallyDisjoint U V := by
  obtain ⟨J, hJV, hJy⟩ := exists_cyclicIntertwiningIsometry_of_equal_diagonal_coefficients U V x y h
  let W := (cyclicClosedSubmodule V y).toSubmodule
  let : CompleteSpace W := (cyclicClosedSubmodule V y).isClosed.completeSpace_coe
  have hW : IsInvariantSubmodule V W := cyclicClosedSubmodule_invariant V y
  let Vw := unitarySubmoduleAction V W hW
  let P := W.subtypeL.adjoint
  have hP : Intertwines V Vw P := (intertwines_unitarySubmoduleAction V W hW).adjoint
  let F := J.toContinuousLinearMap.comp P
  have hF : Intertwines V U F := by
    intro g z
    change J (P (V g z)) = U g (J (P z))
    rw [hP g z]
    exact hJV g (P z)
  let yW : W := ⟨y, mem_cyclicClosedSubmodule V y⟩
  have hPy : P y = yW := by
    apply ext_inner_left ℂ
    intro w
    change ⟪w, W.subtypeL.adjoint y⟫_ℂ = ⟪w, yW⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right]
    rfl
  have hFy : F y = x := by
    change J (P y) = x
    rw [hPy]
    exact hJy
  intro hdisj
  have hf0 := hdisj F hF
  rw [hf0, zero_apply] at hFy
  exact hx hFy.symm

end Mixing
end

/-! ## Mixing.FolnerExistence -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/








/-! # Finite Følner blocks for countable abelian groups -/

section

open Filter Set
open scoped BigOperators Topology

namespace Mixing

variable {G : Type*} [CommGroup G]

noncomputable def powerBox (S : Finset G) (n : ℕ) : Finset G := by
  classical
  exact Finset.univ.image (fun f : ↥S → Fin (n + 1) =>
    ∏ a : ↥S, (a : G) ^ (f a : ℕ))

theorem powerBox_nonempty (S : Finset G) (n : ℕ) : (powerBox S n).Nonempty := by
  classical
  unfold powerBox
  exact ⟨_, Finset.mem_image.mpr ⟨fun _ => 0, Finset.mem_univ _, rfl⟩⟩

theorem powerBox_card_le (S : Finset G) (n : ℕ) :
    (powerBox S n).card ≤ (n + 1) ^ S.card := by
  classical
  unfold powerBox
  refine Finset.card_image_le.trans_eq ?_
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]

theorem powerBox_subset_succ (S : Finset G) (n : ℕ) : powerBox S n ⊆ powerBox S (n + 1) := by
  classical
  unfold powerBox
  rintro x hx
  obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_image.mpr ⟨fun a => (f a).castSucc, Finset.mem_univ _, rfl⟩

theorem mul_mem_powerBox_succ (S : Finset G) (n : ℕ) (a : G) (ha : a ∈ S)
    {x : G} (hx : x ∈ powerBox S n) : a * x ∈ powerBox S (n + 1) := by
  classical
  unfold powerBox at hx ⊢
  obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hx
  let i : S := ⟨a, ha⟩
  let f' (j : S) : Fin (n + 1 + 1) :=
    ⟨(f j : ℕ) + if j = i then 1 else 0, by
      have h := (f j).isLt
      split <;> omega⟩
  refine Finset.mem_image.mpr ⟨f', Finset.mem_univ _, ?_⟩
  simp only [f', pow_add, Finset.prod_mul_distrib]
  have h := Finset.prod_ite_eq' Finset.univ i (fun j : S => (j : G))
  simp only [Finset.mem_univ, ite_true] at h
  have he : (∏ j : S, (j : G) ^ (if j = i then 1 else 0)) = a := by
    simp only [apply_ite, pow_one, pow_zero]
    simpa only [i] using h
  rw [he, mul_comm]

theorem exists_powerBox_small_growth (S : Finset G) (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, ((powerBox S (n + 1)).card : ℝ) ≤ (1 + ε) * (powerBox S n).card := by
  by_contra! hNot
  have hLower (n : ℕ) : (1 + ε) ^ n ≤ ((powerBox S n).card : ℝ) := by
    induction n with
    | zero =>
      rw [pow_zero]
      exact_mod_cast (powerBox_nonempty S 0).card_pos
    | succ n ih =>
      rw [pow_succ, mul_comm]
      exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans (hNot n).le
  have hUpper (n : ℕ) : ((powerBox S n).card : ℝ) ≤ (n + 1 : ℝ) ^ S.card := by
    exact_mod_cast powerBox_card_le S n
  have hLim : Tendsto (fun n : ℕ => (n + 1 : ℝ) ^ S.card / (1 + ε) ^ (n + 1))
      atTop (𝓝 0) := by
    have h := (tendsto_pow_const_div_const_pow_of_one_lt S.card (r := 1 + ε)
      (by linarith)).comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using h
  have hEv := hLim.eventually_lt_const (show 0 < (1 + ε)⁻¹ by positivity)
  obtain ⟨n, hn⟩ := hEv.exists
  have hGe : (1 + ε)⁻¹ ≤ (n + 1 : ℝ) ^ S.card / (1 + ε) ^ (n + 1) := by
    rw [pow_succ, ← div_div, inv_eq_one_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (le_div_iff₀ (by positivity)).mpr (by simpa using (hLower n).trans (hUpper n))
  exact hn.not_ge hGe

theorem exists_finite_block_small_deficit (S : Finset G) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Finset G, E.Nonempty ∧ ∀ a ∈ S,
      finsetDensity E {g | ∀ y ∈ E, g ≠ a * y} ≤ ε := by
  classical
  obtain ⟨n, hn⟩ := exists_powerBox_small_growth S ε hε
  let E := powerBox S n
  have hE : E.Nonempty := powerBox_nonempty _ _
  refine ⟨E, hE, ?_⟩
  intro a ha
  let T := E.image (a * ·)
  have hT : T.card = E.card := Finset.card_image_of_injective _ (mul_right_injective a)
  have hSub : E ∪ T ⊆ powerBox S (n + 1) := by
    apply Finset.union_subset (powerBox_subset_succ S n)
    rintro _ hg
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hg
    exact mul_mem_powerBox_succ S n a ha hx
  have hBound : ((E \ T).card : ℝ) + E.card ≤ ((powerBox S (n + 1)).card : ℝ) := by
    have h := Finset.card_sdiff_add_card E T
    rw [hT] at h
    exact_mod_cast h.le.trans (Finset.card_le_card hSub)
  unfold finsetDensity
  rw [div_le_iff₀ (by exact_mod_cast hE.card_pos)]
  refine le_trans (b := ((E \ T).card : ℝ)) ?_ ?_
  · norm_cast
    apply Finset.card_le_card
    intro g hg
    simp only [Finset.mem_filter, Set.mem_ofPred_eq, Finset.mem_sdiff, T, Finset.mem_image,
      not_exists, not_and] at hg ⊢
    tauto
  change ((powerBox S (n + 1)).card : ℝ) ≤ (1 + ε) * (E.card : ℝ) at hn
  linarith

/-- Every countable abelian group admits a Følner sequence of finite nonempty blocks. -/
theorem exists_isFolnerSequence [Countable G] : ∃ F : ℕ → Finset G, IsFolnerSequence F := by
  classical
  obtain ⟨e, he⟩ := exists_injective_nat G
  let S (n : ℕ) := (Finset.range n).preimage e he.injOn
  choose F hF hDef using fun n : ℕ => exists_finite_block_small_deficit (S n)
    (ε := 1 / (n + 1)) (by positivity)
  refine ⟨F, hF, fun a => ?_⟩
  apply squeeze_zero' (f := fun n => finsetDensity (F n) {g | ∀ y ∈ F n, g ≠ a * y})
    (.of_forall fun n => finsetDensity_nonneg _ _) _ tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [eventually_gt_atTop (e a)] with n hn
  exact hDef n a (by simpa [S] using hn)

end Mixing
end

/-! ## Mixing.WeakMixingBridge -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/







/-! # From ultrafilter vanishing to weak mixing

Apply the prior Jacobs–de Leeuw–Glicksberg certificate's Følner criterion to
the weak operator closure of this paper's unitary representation.
-/

section

open Filter MeasureTheory Set
open scoped InnerProductSpace Mixing Topology

namespace Mixing

variable {G H : Type*} [Group G] [IsMulCommutative G] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Corollary 4 in its singleton form. The ultrafilter itself can be arbitrary. -/
theorem isWeaklyMixing_of_ultrafilterOperator_eq_zero (U : G →* (H ≃ₗᵢ[ℂ] H))
    (p : Ultrafilter G) (hp : ultrafilterOperator U p = 0) :
    IsWeaklyMixing U := by
  classical
  let π := linearRepresentation U
  have hCompact : IsCompact (JdLGBridge.weakOperatorClosure π : Set (H →WOT[ℂ] H)) :=
    weakOperatorClosure_isCompact U
  have hComm (a b : G) : π a * π b = π b * π a := by
    rw [← map_mul, ← map_mul, mul_comm' a b]
  have hAdm := JdLGBridge.admissible_of_commutative hCompact hComm
  let _ : CompactSpace (JdLGBridge.weakOperatorClosure π) := isCompact_iff_compactSpace.mp hCompact
  let _ : MeasurableSpace (JdLGBridge.weakOperatorClosure π) := borel _
  let _ : BorelSpace (JdLGBridge.weakOperatorClosure π) := ⟨rfl⟩
  let _ : MeasurableSpace G := ⊤
  let _ : DiscreteMeasurableSpace G := ⟨fun _ => trivial⟩
  intro x F hF
  let ν (n : ℕ) := JdLGBridge.normalizedRestrictedMeasure Measure.count (F n : Set G)
  have hProb (n : ℕ) : IsProbabilityMeasure (ν n) :=
    JdLGBridge.normalizedCountingBlock_probability (F n) (hF.1 n)
  have hFolner : JdLGBridge.LeftFolnerProbabilities ν atTop := by
    apply (JdLGBridge.leftFolnerProbabilities_counting_iff_strongFolner F hF.1 atTop).mpr
    intro a
    refine (hF.2 a).congr' (.of_forall fun n => ?_)
    unfold finsetDensity
    congr 1
    apply congrArg (fun s : Finset G => (s.card : ℝ))
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter, Set.mem_ofPred_eq,
      not_exists, not_and, ne_eq]
    tauto
  have hStable : JdLGBridge.IsAlmostWeaklyStable (JdLGBridge.closureAction π) x := by
    refine ⟨Ultrafilter.extend (weakClosureInclusion U) p, ?_⟩
    change ultrafilterOperator U p x = 0
    rw [hp, zero_apply]
  have hLim :=
    (JdLGBridge.stable_iff_folnerCoefficientMoments π Measurable.of_discrete ν hProb
      hFolner hAdm x 1 zero_lt_one).mp hStable (InnerProductSpace.toDual ℂ H x)
  have hCoeff (s : G) : InnerProductSpace.toDual ℂ H x (π s x) = ⟪x, U s x⟫_ℂ := rfl
  simpa only [Real.rpow_one, ν, JdLGBridge.integral_normalizedCountingBlock, hCoeff] using hLim

/-- Corollary 4. Every nonempty ultrafilter mixing family forces weak mixing. -/
theorem isWeaklyMixing_of_isUMixing (U : G →* (H ≃ₗᵢ[ℂ] H)) {P : Set (Ultrafilter G)}
    (hP : P.Nonempty) (hU : IsUMixing U P) : IsWeaklyMixing U := by
  obtain ⟨p, hp⟩ := hP
  exact isWeaklyMixing_of_ultrafilterOperator_eq_zero U p (hU p hp)

/-- Proposition 4(ii). Every individual essential ultrafilter tests weak mixing. -/
theorem isWeaklyMixing_iff_ultrafilterOperator_eq_zero_of_essential
    (U : G →* (H ≃ₗᵢ[ℂ] H)) (p : Ultrafilter G) (hp : p ∈ essentialUltrafilters G) :
    IsWeaklyMixing U ↔ ultrafilterOperator U p = 0 :=
  ⟨fun h => isUMixing_essential_of_isWeaklyMixing U h p hp,
    isWeaklyMixing_of_ultrafilterOperator_eq_zero U p⟩

/-- Proposition 4(iii), for a group equipped with a Følner sequence. The
smallest ideal lies in the principal two-sided ideal of any essential ultrafilter. -/
theorem isWeaklyMixing_iff_ultrafilterOperator_eq_zero_of_smallestIdeal_of_folner
    (U : G →* (H ≃ₗᵢ[ℂ] H)) (p : Ultrafilter G) (hp : p ∈ JdLGBridge.smallestIdeal (Ultrafilter G))
    (F : ℕ → Finset G) (hF : IsFolnerSequence F) :
    IsWeaklyMixing U ↔ ultrafilterOperator U p = 0 := by
  refine ⟨fun h => ?_, isWeaklyMixing_of_ultrafilterOperator_eq_zero U p⟩
  have hPos : HasPositiveFolnerDensity (Set.univ : Set G) := by
    refine ⟨F, hF, 1, zero_lt_one, Filter.Eventually.frequently (.of_forall fun n => ?_)⟩
    have hCard : (F n).card ≠ 0 := (hF.1 n).card_ne_zero
    simp [finsetDensity, hCard]
  obtain ⟨q, hq, _⟩ := exists_essentialUltrafilter_mem_of_hasPositiveFolnerDensity hPos
  let I : Set (Ultrafilter G) := {x | ∃ a b : Ultrafilter G, x = a * q * b}
  have hI : JdLGBridge.IsTwoSidedIdeal I := by
    constructor
    · rintro a _ ⟨b, c, rfl⟩
      exact ⟨a * b, c, by simp only [mul_assoc]⟩
    · rintro _ ⟨a, b, rfl⟩ c
      exact ⟨a, b * c, mul_assoc _ _ _⟩
  have hIn : I.Nonempty := ⟨q * q * q, q, q, rfl⟩
  obtain ⟨a, b, heq⟩ := JdLGBridge.smallestIdeal_subset hIn hI hp
  rw [heq, ultrafilterOperator_mul, ultrafilterOperator_mul,
    isUMixing_essential_of_isWeaklyMixing U h q hq, mul_zero, zero_mul]

/-- Proposition 4(iii). Every member of the smallest two-sided ideal of the
Stone–Čech semigroup tests weak mixing on a countable abelian group. -/
theorem isWeaklyMixing_iff_ultrafilterOperator_eq_zero_of_smallestIdeal
    {G : Type*} [CommGroup G] [Countable G] (U : G →* (H ≃ₗᵢ[ℂ] H))
    (p : Ultrafilter G) (hp : p ∈ JdLGBridge.smallestIdeal (Ultrafilter G)) :
    IsWeaklyMixing U ↔ ultrafilterOperator U p = 0 := by
  obtain ⟨F, hF⟩ := exists_isFolnerSequence (G := G)
  exact isWeaklyMixing_iff_ultrafilterOperator_eq_zero_of_smallestIdeal_of_folner U p hp F hF

end Mixing
end

/-! ## Mixing.SpectralWeakMixing -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/






/-! # Wiener's criterion along Følner sequences -/

section

open Filter MeasureTheory Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Topology

namespace Mixing

variable {G : Type*} [Group G]

/-- The average of a dual character over a finite block. -/
noncomputable def dualCharacterAverage (F : Finset G) (χ : DiscreteDual G) : ℂ :=
  (∑ g ∈ F, dualCharacters g χ) / (F.card : ℂ)

theorem norm_dualCharacterAverage_le_one (F : Finset G) (χ : DiscreteDual G) :
    ‖dualCharacterAverage F χ‖ ≤ 1 := by
  have hBound : ‖∑ g ∈ F, dualCharacters g χ‖ ≤ (F.card : ℝ) :=
    (norm_sum_le _ _).trans_eq (by
      change (∑ g ∈ F, ‖(dualEvaluation g χ : ℂ)‖) = _
      simp)
  unfold dualCharacterAverage
  rw [norm_div, Complex.norm_natCast]
  exact div_le_one_of_le₀ hBound (Nat.cast_nonneg _)

theorem folner_leftFolnerProbabilities {F : ℕ → Finset G} (hF : IsFolnerSequence F)
    [MeasurableSpace G] [DiscreteMeasurableSpace G] :
    JdLGBridge.LeftFolnerProbabilities
      (fun n => JdLGBridge.normalizedRestrictedMeasure Measure.count (F n : Set G)) atTop := by
  classical
  apply (JdLGBridge.leftFolnerProbabilities_counting_iff_strongFolner F hF.1 atTop).mpr
  intro a
  refine (hF.2 a).congr' (.of_forall fun n => ?_)
  unfold finsetDensity
  congr 1
  apply congrArg (fun s : Finset G => (s.card : ℝ))
  ext t
  simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter, Set.mem_ofPred_eq,
    not_exists, not_and, ne_eq]
  tauto

/-- A nontrivial character has zero mean along every Følner sequence. -/
theorem tendsto_dualCharacterAverage_zero {F : ℕ → Finset G} (hF : IsFolnerSequence F)
    (χ : DiscreteDual G) (hχ : χ ≠ 1) :
    Tendsto (fun n => dualCharacterAverage (F n) χ) atTop (𝓝 0) := by
  classical
  let _ : TopologicalSpace G := ⊥
  let _ : MeasurableSpace G := ⊤
  let _ : DiscreteMeasurableSpace G := ⟨fun _ => trivial⟩
  let c (g : G) : ℂ := (χ g : Circle)
  have hne : ∃ a : G, c a ≠ 1 := by
    by_contra! hh
    apply hχ
    apply PontryaginDual.ext
    intro g
    apply Subtype.ext
    exact hh g
  obtain ⟨a, ha⟩ := hne
  let D (n : ℕ) : ℂ := ((∑ g ∈ F n, c (a * g)) / ((F n).card : ℂ)) - dualCharacterAverage (F n) χ
  have hD (n : ℕ) : D n = (c a - 1) * dualCharacterAverage (F n) χ := by
    have hMul (g : G) : c (a * g) = c a * c g := by
      change ((χ (a * g) : Circle) : ℂ) = _
      rw [map_mul, Circle.coe_mul]
    change ((∑ g ∈ F n, c (a * g)) / ((F n).card : ℂ)) - dualCharacterAverage (F n) χ = _
    rw [sub_mul, one_mul]
    congr 1
    change (∑ g ∈ F n, c (a * g)) / ((F n).card : ℂ) =
      c a * ((∑ g ∈ F n, c g) / ((F n).card : ℂ))
    simp only [hMul]
    rw [← Finset.mul_sum, mul_div_assoc]
  have hFol := folner_leftFolnerProbabilities hF
  have hBoundRe (g : G) : ‖(c g).re‖ ≤ 1 :=
    (Complex.abs_re_le_norm (c g)).trans_eq (Circle.norm_coe (χ g))
  have hBoundIm (g : G) : ‖(c g).im‖ ≤ 1 :=
    (Complex.abs_im_le_norm (c g)).trans_eq (Circle.norm_coe (χ g))
  have hre (n : ℕ) : (D n).re =
      (∑ g ∈ F n, (c (a * g)).re) / (F n).card - (∑ g ∈ F n, (c g).re) / (F n).card := by
    simp only [D, dualCharacterAverage, Complex.sub_re, ← Complex.ofReal_natCast, Complex.div_ofReal_re]
    exact congrArg₂ (· - ·)
      (congrArg (fun r : ℝ => r / (F n).card) (map_sum Complex.reCLM _ _))
      (congrArg (fun r : ℝ => r / (F n).card) (map_sum Complex.reCLM _ _))
  have him (n : ℕ) : (D n).im =
      (∑ g ∈ F n, (c (a * g)).im) / (F n).card - (∑ g ∈ F n, (c g).im) / (F n).card := by
    simp only [D, dualCharacterAverage, Complex.sub_im, ← Complex.ofReal_natCast, Complex.div_ofReal_im]
    exact congrArg₂ (· - ·)
      (congrArg (fun r : ℝ => r / (F n).card) (map_sum Complex.imCLM _ _))
      (congrArg (fun r : ℝ => r / (F n).card) (map_sum Complex.imCLM _ _))
  have hLim : Tendsto D atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hFol a (ε / 2) (half_pos hε)] with n hn
    have hr := hn (fun g => (c g).re) Measurable.of_discrete hBoundRe
    have hi := hn (fun g => (c g).im) Measurable.of_discrete hBoundIm
    simp only [JdLGBridge.integral_normalizedCountingBlock] at hr hi
    rw [dist_zero_right]
    apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
    rw [hre, him]
    exact (add_lt_add hr hi).trans_eq (add_halves ε)
  have hc : c a - 1 ≠ 0 := sub_ne_zero.mpr ha
  have h := (tendsto_const_nhds (x := (c a - 1)⁻¹)).mul hLim
  rw [mul_zero] at h
  simpa only [hD, ← mul_assoc, inv_mul_cancel₀ hc, one_mul] using h


section MeanSquares

variable [Countable G]

theorem integral_dualCharProduct_eq_norm_sq (μ : Measure (DiscreteDual G)) [IsFiniteMeasure μ]
    (g : G) :
    (∫ z : DiscreteDual G × DiscreteDual G, dualCharacters g (z.1 * z.2⁻¹) ∂μ.prod μ) =
      Complex.ofReal (‖spectralFourier μ g‖ ^ 2) := by
  let _ : TopologicalSpace G := ⊥
  calc
    _ = ∫ z : DiscreteDual G × DiscreteDual G,
      (dualCharacters g z.1) * conj (dualCharacters g z.2) ∂μ.prod μ := by
      apply integral_congr_ae
      exact .of_forall fun z => by
        change ((z.1 g * (z.2 g)⁻¹ : Circle) : ℂ) = ((z.1 g : Circle) : ℂ) * conj ((z.2 g : Circle) : ℂ)
        rw [Circle.coe_mul, Circle.coe_inv_eq_conj]
    _ = (∫ χ, dualCharacters g χ ∂μ) * ∫ χ, conj (dualCharacters g χ) ∂μ :=
      integral_prod_mul (μ := μ) (ν := μ) (fun χ => dualCharacters g χ)
        (fun χ => conj (dualCharacters g χ))
    _ = _ := by
      rw [integral_conj]
      change spectralFourier μ g * conj (spectralFourier μ g) = _
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Wiener's atomless direction: squared Fourier coefficients have zero
average along every Følner sequence. -/
theorem tendsto_mean_square_spectralFourier_zero {F : ℕ → Finset G} (hF : IsFolnerSequence F)
    (μ : Measure (DiscreteDual G)) [IsFiniteMeasure μ] [NullSingletonClass μ] :
    Tendsto (fun n => (∑ g ∈ F n, ‖spectralFourier μ g‖ ^ 2) / (F n).card) atTop (𝓝 0) := by
  let _ : TopologicalSpace G := ⊥
  let f (n : ℕ) (z : DiscreteDual G × DiscreteDual G) :=
    dualCharacterAverage (F n) (z.1 * z.2⁻¹)
  have hCont (n : ℕ) : Continuous (f n) := by
    apply Continuous.div_const
    apply continuous_finsetSum
    intro g _
    exact (dualCharacters g).continuous.comp (continuous_fst.mul continuous_snd.inv)
  have hDiag : (μ.prod μ) {z : DiscreteDual G × DiscreteDual G | z.1 = z.2} = 0 := by
    rw [Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet]
    have he (χ : DiscreteDual G) :
        Prod.mk χ ⁻¹' {z : DiscreteDual G × DiscreteDual G | z.1 = z.2} = {χ} := by
      ext ψ
      exact eq_comm
    simp only [he, measure_singleton, lintegral_zero]
  have hAe : ∀ᵐ z ∂μ.prod μ, z.1 ≠ z.2 := by
    simpa only [ae_iff, Ne, not_not] using hDiag
  have ht : Tendsto (fun n => ∫ z, f n z ∂μ.prod μ) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence (μ := μ.prod μ) (fun _ => (1 : ℝ))
        (fun n => (hCont n).aestronglyMeasurable) (integrable_const _)
        (fun n => .of_forall fun z => norm_dualCharacterAverage_le_one _ _)
        (hAe.mono fun z hz => tendsto_dualCharacterAverage_zero hF _
          (fun h => hz (mul_inv_eq_one.mp h)))
  have hInt (g : G) : Integrable (fun z : DiscreteDual G × DiscreteDual G =>
      dualCharacters g (z.1 * z.2⁻¹)) (μ.prod μ) := by
    exact ((dualCharacters g).continuous.comp (continuous_fst.mul continuous_snd.inv)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hRe (n : ℕ) : (∫ z, f n z ∂μ.prod μ).re =
      (∑ g ∈ F n, ‖spectralFourier μ g‖ ^ 2) / (F n).card := by
    have hIntSum := integral_finsetSum (μ := μ.prod μ) (s := F n) (fun g _ => hInt g)
    have he : (∫ z, f n z ∂μ.prod μ) =
        (∑ g ∈ F n, (Complex.ofReal (‖spectralFourier μ g‖ ^ 2))) / ((F n).card : ℂ) := by
      unfold f dualCharacterAverage
      simp only [div_eq_inv_mul]
      rw [integral_const_mul]
      rw [hIntSum]
      simp only [integral_dualCharProduct_eq_norm_sq]
    rw [he, ← Complex.ofReal_natCast, Complex.div_ofReal_re]
    congr 1
    exact (map_sum Complex.reCLM _ _).trans (Finset.sum_congr rfl fun _ _ => Complex.ofReal_re _)
  have h' := (Complex.continuous_re.tendsto (0 : ℂ)).comp ht
  simpa only [Function.comp_def, hRe, Complex.zero_re] using h'

end MeanSquares

section WeakMixing

variable [Countable G] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

theorem isWeaklyMixing_of_all_vector_measures_atomless [IsMulCommutative G]
    (U : G →* (H ≃ₗᵢ[ℂ] H)) (h : ∀ x : H, NullSingletonClass (dualVectorSpectralMeasure U x)) :
    IsWeaklyMixing U := by
  intro x F hF
  let _ := h x
  let μ := dualVectorSpectralMeasure U x
  have hSq (E : ℕ → Finset G) (hE : IsFolnerSequence E) :
      Tendsto (fun n => (∑ g ∈ E n, ‖⟪x, U g x⟫_ℂ‖ ^ 2) / (E n).card) atTop (𝓝 0) := by
    simpa only [μ, spectralFourier_dualVectorSpectralMeasure] using
      tendsto_mean_square_spectralFourier_zero hE μ
  have hbound (g : G) : ‖⟪x, U g x⟫_ℂ‖ ≤ ‖x‖ * ‖x‖ := by
    simpa only [(U g).norm_map] using norm_inner_le_norm x (U g x)
  apply tendsto_zero_average_of_finsetDensity_threshold_zero (fun _ => norm_nonneg _) hbound hF.1
  intro δ hδ
  by_contra hn
  have hPos : HasPositiveFolnerDensity {g | δ ≤ ‖⟪x, U g x⟫_ℂ‖} :=
    ⟨F, hF, not_tendsto_finsetDensity_zero_iff.mp hn⟩
  have hSet : {g | δ ^ 2 ≤ ‖⟪x, U g x⟫_ℂ‖ ^ 2} = {g | δ ≤ ‖⟪x, U g x⟫_ℂ‖} := by
    ext g
    exact sq_le_sq₀ hδ.le (norm_nonneg _)
  rw [← hSet] at hPos
  obtain ⟨E, hE, hFail⟩ := not_tendsto_zero_of_hasPositiveFolnerDensity
    (fun _ => sq_nonneg _) (sq_pos_of_pos hδ) hPos
  exact hFail (hSq E hE)

theorem isWeaklyMixing_iff_all_vector_measures_atomless
    {G : Type*} [CommGroup G] [Countable G] (U : G →* (H ≃ₗᵢ[ℂ] H)) :
    IsWeaklyMixing U ↔ ∀ x : H, NullSingletonClass (dualVectorSpectralMeasure U x) := by
  refine ⟨fun h x => ?_, isWeaklyMixing_of_all_vector_measures_atomless U⟩
  obtain ⟨F, hF⟩ := exists_isFolnerSequence (G := G)
  have hPos : HasPositiveFolnerDensity (Set.univ : Set G) := by
    refine ⟨F, hF, 1, zero_lt_one, Filter.Eventually.frequently (.of_forall fun n => ?_)⟩
    have hCard : (F n).card ≠ 0 := (hF.1 n).card_ne_zero
    simp [finsetDensity, hCard]
  obtain ⟨p, hp, _⟩ := exists_essentialUltrafilter_mem_of_hasPositiveFolnerDensity hPos
  have hz := isUMixing_essential_of_isWeaklyMixing U h p hp
  let _ := vectorSpectralMeasure_noAtoms_of_ultrafilterOperator_apply_eq_zero U x p
    (show ultrafilterOperator U p x = 0 by rw [hz, zero_apply])
  constructor
  intro χ
  rw [dualVectorSpectralMeasure, Measure.map_apply (spectralPointDual_continuous U).measurable
    (measurableSet_singleton _)]
  exact (Set.subsingleton_singleton.preimage (spectralPointDual_injective U)).measure_zero _

/-- Theorem 6.1(i) in the positive maximal spectral measure class. -/
theorem theorem6_1_i_equivalent_positiveMeasureClass
    {G : Type*} [CommGroup G] [Countable G] (U : G →* (H ≃ₗᵢ[ℂ] H))
    (x : H) (hx : IsMaximalSpectralVector U x) :
    IsWeaklyMixing U ↔
      ∀ (ν : Measure (DiscreteDual G)) [IsFiniteMeasure ν],
        ν ≪ dualVectorSpectralMeasure U x → dualVectorSpectralMeasure U x ≪ ν → NullSingletonClass ν := by
  rw [isWeaklyMixing_iff_all_vector_measures_atomless U]
  constructor
  · intro h ν _ hν _
    let _ := h x
    exact ⟨fun _ => hν (measure_singleton _)⟩
  · intro h y
    let σ := dualVectorSpectralMeasure U x
    let _ := @h σ _ (Measure.AbsolutelyContinuous.refl σ) (Measure.AbsolutelyContinuous.refl σ)
    exact ⟨fun _ => hx y (measure_singleton _)⟩

end WeakMixing

end Mixing
end

/-! ## Mixing.SpectralTypeTheorem -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/





/-! # The spectral characterization of mixing -/

section

open Filter MeasureTheory Set TopologicalSpace
open scoped Mixing Topology

namespace Mixing

variable {G H : Type*} [CommGroup G] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]

variable (U : G →* (H ≃ₗᵢ[ℂ] H))

/-- The finite positive representatives of the maximal spectral type. -/
def maximalSpectralType : Set (Measure (DiscreteDual G)) :=
  {ν | IsFiniteMeasure ν ∧ ∃ x : H, IsMaximalSpectralVector U x ∧
    ν ≪ dualVectorSpectralMeasure U x ∧ dualVectorSpectralMeasure U x ≪ ν}

theorem maximalSpectralType_nonempty : (maximalSpectralType U).Nonempty := by
  obtain ⟨x, hx⟩ := exists_isMaximalSpectralVector U
  let σ := dualVectorSpectralMeasure U x
  exact ⟨σ, inferInstance, x, hx, Measure.AbsolutelyContinuous.refl σ, Measure.AbsolutelyContinuous.refl σ⟩

/-- Theorem 6.1(i). Weak mixing is equivalent to continuity of the maximal spectral type. -/
theorem theorem6_1_i [Countable G] :
    IsWeaklyMixing U ↔ ∀ ν ∈ maximalSpectralType U, NullSingletonClass ν := by
  constructor
  · rintro h ν ⟨hFinite, x, hx, hν, hν'⟩
    have hClass := (theorem6_1_i_equivalent_positiveMeasureClass U x hx).mp h
    exact @hClass ν hFinite hν hν'
  · intro h
    obtain ⟨x, hx⟩ := exists_isMaximalSpectralVector U
    apply (theorem6_1_i_equivalent_positiveMeasureClass U x hx).mpr
    intro ν hFinite hν hν'
    exact h ν ⟨hFinite, x, hx, hν, hν'⟩

/-- Theorem 6.1(ii). An ultrafilter mixing representation has ultrafilter
mixing Fourier transforms on the whole maximal spectral type. -/
theorem theorem6_1_ii (P : Set (Ultrafilter G)) :
    IsUMixing U P ↔ ∀ ν ∈ maximalSpectralType U, ∀ p ∈ P, ∀ q : Ultrafilter G,
      Tendsto (spectralFourier ν) ((q * p : Ultrafilter G) : Filter G) (𝓝 0) := by
  constructor
  · rintro h ν ⟨hFinite, x, hx, hν, hν'⟩
    have hClass := (theorem6_1_ii_equivalent_positiveMeasureClass U P x hx).mp h
    exact @hClass ν hFinite hν hν'
  · intro h
    obtain ⟨x, hx⟩ := exists_isMaximalSpectralVector U
    apply (theorem6_1_ii_equivalent_positiveMeasureClass U P x hx).mpr
    intro ν hFinite hν hν'
    exact h ν ⟨hFinite, x, hx, hν, hν'⟩

/-- Theorem 6.1(iii). Strong mixing is equivalent to the Rajchman condition
on the maximal spectral type. -/
theorem theorem6_1_iii :
    IsStronglyMixing U ↔ ∀ ν ∈ maximalSpectralType U, Tendsto (spectralFourier ν) cofinite (𝓝 0) := by
  constructor
  · rintro h ν ⟨hFinite, x, hx, hν, hν'⟩
    have hClass := (theorem6_1_iii_equivalent_positiveMeasureClass U x hx).mp h
    exact @hClass ν hFinite hν hν'
  · intro h
    obtain ⟨x, hx⟩ := exists_isMaximalSpectralVector U
    apply (theorem6_1_iii_equivalent_positiveMeasureClass U x hx).mpr
    intro ν hFinite hν hν'
    exact h ν ⟨hFinite, x, hx, hν, hν'⟩

/-- Theorem 6.1(iv), taking the reference measure to be Haar measure. -/
theorem theorem6_1_iv (reference : Measure (DiscreteDual G)) :
    (∀ y : H, dualVectorSpectralMeasure U y ≪ reference) ↔
      ∀ ν ∈ maximalSpectralType U, ν ≪ reference := by
  constructor
  · rintro h ν ⟨hFinite, x, hx, hν, hν'⟩
    have hClass := (theorem6_1_iv_equivalent_positiveMeasureClass U reference x hx).mp h
    exact @hClass ν hFinite hν hν'
  · intro h
    obtain ⟨x, hx⟩ := exists_isMaximalSpectralVector U
    apply (theorem6_1_iv_equivalent_positiveMeasureClass U reference x hx).mpr
    intro ν hFinite hν hν'
    exact h ν ⟨hFinite, x, hx, hν, hν'⟩

end Mixing
end

/-! ## Mixing.SpectralTypeDisjointness -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/










/-! # Spectral disjointness and the maximal spectral measures -/

section

open Filter MeasureTheory Set TopologicalSpace
open scoped ComplexConjugate ENNReal InnerProductSpace Mixing Topology

namespace Mixing

variable {G H K : Type*} [CommGroup G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable (U : G →* (H ≃ₗᵢ[ℂ] H)) (V : G →* (K ≃ₗᵢ[ℂ] K))

/-- The image of a vector under an intertwiner has the same spectral measure
as the image under the positive factor of that intertwiner. -/
theorem dualVectorSpectralMeasure_intertwiner_eq (J : H →L[ℂ] K)
    (hJ : Intertwines U V J) (x : H) :
    dualVectorSpectralMeasure V (J x) =
      dualVectorSpectralMeasure U (CFC.sqrt (J.adjoint.comp J) x) := by
  let A := J.adjoint.comp J
  let B := CFC.sqrt A
  have hA : 0 ≤ A := ContinuousLinearMap.nonneg_iff_isPositive.mpr J.isPositive_adjoint_comp_self
  have hBsa : IsSelfAdjoint B := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg A)
  have hBsq : B * B = A := CFC.sqrt_mul_sqrt_self A hA
  have hComm (g : G) : Commute A (linearRepresentation U g) := by
    show A * linearRepresentation U g = linearRepresentation U g * A
    ext z
    change J.adjoint (J (U g z)) = U g (J.adjoint (J z))
    rw [hJ g z, hJ.adjoint g (J z)]
  have hBComm (g : G) : Commute B (linearRepresentation U g) := by
    dsimp only [B]
    rw [CFC.sqrt_eq_real_sqrt A hA]
    exact (hComm g).cfcₙ_real Real.sqrt
  apply eq_of_spectralFourier_eq
  intro g
  rw [spectralFourier_dualVectorSpectralMeasure, spectralFourier_dualVectorSpectralMeasure]
  change ⟪J x, V g (J x)⟫_ℂ = ⟪B x, U g (B x)⟫_ℂ
  have hCommx : B (U g x) = U g (B x) :=
    DFunLike.congr_fun (hBComm g).eq x
  calc
    _ = ⟪J x, J (U g x)⟫_ℂ := by rw [hJ]
    _ = ⟪x, A (U g x)⟫_ℂ := (J.adjoint_inner_right _ _).symm
    _ = ⟪x, B (B (U g x))⟫_ℂ := by rw [← hBsq]; rfl
    _ = ⟪x, B (U g (B x))⟫_ℂ := by rw [hCommx]
    _ = _ := by
      have h := B.adjoint_inner_right x (U g (B x))
      rw [show B.adjoint = B from hBsa.star_eq] at h
      exact h

set_option maxHeartbeats 1200000 in
omit [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] in
/-- Matrix coefficients in the cyclic spectral representation are weighted
integrals with weight equal to the squared modulus of the input vector. -/
theorem inner_cyclicSpectralIsometry_diag (x : H) (g : G)
    (w : Lp ℂ 2 (vectorSpectralMeasure U x)) :
    ⟪cyclicSpectralIsometry U x w, U g (cyclicSpectralIsometry U x w)⟫_ℂ =
      ∫ z, conj (w z) * (spectralCoefficient U g z * w z) ∂vectorSpectralMeasure U x := by
  let μ := vectorSpectralMeasure U x
  let f := spectralCoefficient U g
  have hf : MemLp f ∞ μ := MemLp.of_bound f.continuous.aestronglyMeasurable 1
    (.of_forall fun z => by simp [f, spectralCoefficient_apply, Circle.norm_coe])
  let a := hf.toLp f
  let L : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := fun b => a • b
      map_add' := Lp.add_smul a
      map_smul' := fun c b => (Lp.smul_comm c a b).symm }
  let M := L.mkContinuous ‖a‖ (fun b => Lp.norm_smul_le (r := 2) a b)
  let C := ContinuousMap.toLp (E := ℂ) 2 μ ℂ
  let E := cyclicSpectralIsometry U x
  have hD := ContinuousMap.toLp_denseRange (p := 2) ℂ μ ℂ ENNReal.ofNat_ne_top
  have hM (b : C(RepresentationSpectrum U, ℂ)) : M (C b) = C (f * b) := by
    apply Lp.ext
    change (a • C b : Lp ℂ 2 μ) =ᵐ[μ] C (f * b)
    filter_upwards [Lp.coeFn_lpSMul (r := 2) a (C b), hf.coeFn_toLp,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ b,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (f * b)] with z hz ha hb hc
    rw [hz, hc]
    change a z * (C b) z = f z * b z
    exact congrArg₂ (· * ·) ha hb
  have hE : (fun b => E (M b)) ∘ C = (fun b => U g (E b)) ∘ C := by
    funext b
    change cyclicSpectralIsometry U x (M (C b)) = U g (cyclicSpectralIsometry U x (C b))
    rw [hM, cyclicSpectralIsometry_toLp, cyclicSpectralIsometry_toLp, map_mul]
    change spectralCalculus U f (spectralCalculus U b x) = U g (spectralCalculus U b x)
    rw [show spectralCalculus U f = linearRepresentation U g from spectralCalculus_spectralCoefficient U g]
    rfl
  have hEw : E (M w) = U g (E w) := congrFun
    (hD.equalizer (E.continuous.comp M.continuous) ((U g).continuous.comp E.continuous) hE) w
  change ⟪E w, U g (E w)⟫_ℂ = _
  rw [← hEw, E.inner_map_map, L2.inner_def]
  apply integral_congr_ae
  have hMw := Lp.coeFn_lpSMul (r := 2) a w
  filter_upwards [hMw, hf.coeFn_toLp] with z hz ha
  change inner ℂ (w z) ((a • w : Lp ℂ 2 μ) z) = _
  rw [hz, RCLike.inner_apply']
  change conj (w z) * (a z * w z) = conj (w z) * (f z * w z)
  rw [ha]

omit [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] in
/-- Every finite positive measure dominated by a vector spectral measure is
itself a vector spectral measure in the same representation. -/
theorem exists_dualVectorSpectralMeasure_eq_of_ac [Countable G] (x : H) (ν : Measure (DiscreteDual G))
    [IsFiniteMeasure ν] (hν : ν ≪ dualVectorSpectralMeasure U x) :
    ∃ y : H, dualVectorSpectralMeasure U y = ν := by
  let μ := vectorSpectralMeasure U x
  let σ := dualVectorSpectralMeasure U x
  let e := spectralPointDual U
  let ρ (χ : DiscreteDual G) := (ν.rnDeriv σ χ).toReal
  let w (z : RepresentationSpectrum U) : ℂ := Real.sqrt (ρ (e z))
  have he : Measurable e := (spectralPointDual_continuous U).measurable
  have hρ : Measurable ρ := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hwm : Measurable w := Complex.continuous_ofReal.measurable.comp
    (Real.continuous_sqrt.measurable.comp (hρ.comp he))
  have hw_sq (z : RepresentationSpectrum U) : ‖w z‖ ^ 2 = ρ (e z) := by
    rw [show ‖w z‖ = |Real.sqrt (ρ (e z))| from Complex.norm_real _,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt ENNReal.toReal_nonneg]
  have hw : MemLp w 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm hwm.aestronglyMeasurable).mpr
    simp only [hw_sq]
    change Integrable ((fun χ => (ν.rnDeriv σ χ).toReal) ∘ e) μ
    exact (Measure.integrable_toReal_rnDeriv (μ := ν) (ν := σ)).comp_measurable he
  let v := hw.toLp w
  refine ⟨cyclicSpectralIsometry U x v, eq_of_spectralFourier_eq _ _ ?_⟩
  intro g
  rw [spectralFourier_dualVectorSpectralMeasure, inner_cyclicSpectralIsometry_diag]
  have hIntegrand : (fun z => conj (v z) * (spectralCoefficient U g z * v z)) =ᵐ[μ]
      fun z => (ρ (e z) : ℂ) * (dualEvaluation g (e z) : ℂ) := by
    filter_upwards [hw.coeFn_toLp] with z hz
    change v z = w z at hz
    rw [hz]
    have hStar : conj (w z) = w z := Complex.conj_ofReal _
    rw [hStar]
    change w z * ((dualEvaluation g (e z) : ℂ) * w z) = _
    have hSquare : w z * w z = (ρ (e z) : ℂ) := by
      rw [show w z = (Real.sqrt (ρ (e z)) : ℂ) from rfl, ← Complex.ofReal_mul,
        Real.mul_self_sqrt ENNReal.toReal_nonneg]
    calc
      _ = (w z * w z) * (dualEvaluation g (e z) : ℂ) := by ring
      _ = _ := by rw [hSquare]
  have hMeas : Measurable fun χ => (ρ χ : ℂ) * (dualEvaluation g χ : ℂ) :=
    (Complex.continuous_ofReal.measurable.comp hρ).mul
      (continuous_subtype_val.comp (dualEvaluation g).continuous).measurable
  calc
    _ = ∫ z, (ρ (e z) : ℂ) * (dualEvaluation g (e z) : ℂ) ∂μ := integral_congr_ae hIntegrand
    _ = ∫ χ, (ρ χ : ℂ) * (dualEvaluation g χ : ℂ) ∂σ :=
      (integral_map he.aemeasurable hMeas.aestronglyMeasurable).symm
    _ = _ := integral_rnDeriv_smul hν

/-- Mutually singular maximal spectral measures exclude all nonzero intertwiners. -/
theorem spectrallyDisjoint_of_maximalSpectralVectors_mutuallySingular
    (x : H) (y : K) (hx : IsMaximalSpectralVector U x) (hy : IsMaximalSpectralVector V y)
    (hSing : dualVectorSpectralMeasure U x ⟂ₘ dualVectorSpectralMeasure V y) :
    SpectrallyDisjoint U V := by
  intro J hJ
  ext z
  have hEq := dualVectorSpectralMeasure_intertwiner_eq V U J hJ z
  have hAc : dualVectorSpectralMeasure U (J z) ≪ dualVectorSpectralMeasure V y := by
    rw [hEq]
    exact hy _
  have hSing' := hSing.mono_ac (hx (J z)) Measure.AbsolutelyContinuous.rfl
  have hZero := Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular hAc hSing'
  have hMass : dualVectorSpectralMeasure U (J z) univ = 0 := by simp [hZero]
  simp only [dualVectorSpectralMeasure_univ, ENNReal.ofReal_eq_zero] at hMass
  have hz : J z = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (J z)])
  simpa only [zero_apply] using hz

/-- The characterization from Section 2.3, expressed using representatives
of the maximal spectral types of the two unitary representations. -/
theorem spectrallyDisjoint_iff_maximalSpectralVectors_mutuallySingular [Countable G]
    (x : H) (y : K) (hx : IsMaximalSpectralVector U x) (hy : IsMaximalSpectralVector V y) :
    SpectrallyDisjoint U V ↔ dualVectorSpectralMeasure U x ⟂ₘ dualVectorSpectralMeasure V y := by
  refine ⟨?_, spectrallyDisjoint_of_maximalSpectralVectors_mutuallySingular U V x y hx hy⟩
  intro hd
  by_contra hn
  let μ := dualVectorSpectralMeasure U x
  let ν := dualVectorSpectralMeasure V y
  let γ := ν.withDensity (μ.rnDeriv ν)
  have hγU : γ ≤ μ := Measure.withDensity_rnDeriv_le μ ν
  let _ : IsFiniteMeasure γ := isFiniteMeasure_of_le μ hγU
  have hγV : γ ≪ ν := withDensity_absolutelyContinuous _ _
  have hγ : γ ≠ 0 := by
    intro h0
    have h := Measure.singularPart_add_rnDeriv μ ν
    change μ.singularPart ν + γ = μ at h
    rw [h0, add_zero] at h
    exact hn ((Measure.singularPart_eq_self).mp h)
  obtain ⟨u, hu⟩ := exists_dualVectorSpectralMeasure_eq_of_ac U x γ (Measure.absolutelyContinuous_of_le hγU)
  obtain ⟨v, hv⟩ := exists_dualVectorSpectralMeasure_eq_of_ac V y γ hγV
  have hu' : u ≠ 0 := by
    intro h0
    apply hγ
    rw [← hu, h0, ← Measure.measure_univ_eq_zero, dualVectorSpectralMeasure_univ]
    simp
  have hCoeff (g : G) : ⟪u, U g u⟫_ℂ = ⟪v, V g v⟫_ℂ := by
    rw [← spectralFourier_dualVectorSpectralMeasure, ← spectralFourier_dualVectorSpectralMeasure, hu, hv]
  exact (not_spectrallyDisjoint_of_equal_diagonal_coefficients U V u v hu' hCoeff) hd

/-- In separable Hilbert spaces spectral disjointness is mutual singularity
of the maximal spectral types. -/
theorem spectrallyDisjoint_iff_maximalSpectralTypes_mutuallySingular [Countable G]
    [SeparableSpace H] [SeparableSpace K] :
    SpectrallyDisjoint U V ↔
      ∀ μ ∈ maximalSpectralType U, ∀ ν ∈ maximalSpectralType V, μ ⟂ₘ ν := by
  constructor
  · rintro h μ ⟨_, x, hx, hμ, _⟩ ν ⟨_, y, hy, hν, _⟩
    exact ((spectrallyDisjoint_iff_maximalSpectralVectors_mutuallySingular U V x y hx hy).mp h).mono_ac hμ hν
  · intro h
    obtain ⟨x, hx⟩ := exists_isMaximalSpectralVector U
    obtain ⟨y, hy⟩ := exists_isMaximalSpectralVector V
    apply (spectrallyDisjoint_iff_maximalSpectralVectors_mutuallySingular U V x y hx hy).mpr
    exact h _ ⟨inferInstance, x, hx, Measure.AbsolutelyContinuous.rfl, Measure.AbsolutelyContinuous.rfl⟩
      _ ⟨inferInstance, y, hy, Measure.AbsolutelyContinuous.rfl, Measure.AbsolutelyContinuous.rfl⟩

end Mixing
end

/-! ## Mixing.CyclicEigenvectors -/

section

noncomputable section

namespace Mixing

open MeasureTheory Set Filter
open scoped ComplexConjugate Topology

variable {G H : Type*} [CommGroup G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [CompleteSpace H]

/-- Failure of weak mixing yields a nonzero joint eigenvector. -/
theorem exists_eigenvector_of_not_isWeaklyMixing [Countable G]
    (U : G →* (H ≃ₗᵢ[ℂ] H)) (h : ¬ IsWeaklyMixing U) :
    ∃ χ : G →* Circle, ∃ v : H, v ≠ 0 ∧ ∀ g, U g v = (χ g : ℂ) • v := by
  rw [isWeaklyMixing_iff_all_vector_measures_atomless] at h
  push Not at h
  obtain ⟨x, hx⟩ := h
  have hatom : ∃ χ : DiscreteDual G, dualVectorSpectralMeasure U x {χ} ≠ 0 := by
    by_contra! hzero
    exact hx ⟨hzero⟩
  obtain ⟨χ, hχ⟩ := hatom
  have hDirac : Measure.dirac χ ≪ dualVectorSpectralMeasure U x := by
    apply Measure.AbsolutelyContinuous.mk
    intro A hA hzero
    rw [Measure.dirac_apply' _ hA]
    have hnot : χ ∉ A := by
      intro hmem
      have hle := measure_mono (μ := dualVectorSpectralMeasure U x)
        (Set.singleton_subset_iff.mpr hmem)
      exact hχ (nonpos_iff_eq_zero.mp (hzero ▸ hle))
    simp [hnot]
  obtain ⟨v, hv⟩ := exists_dualVectorSpectralMeasure_eq_of_ac U x (Measure.dirac χ) hDirac
  let : TopologicalSpace G := ⊥
  let a : G →* Circle := (χ : G →ₜ* Circle).toMonoidHom
  have hcoeff (g : G) : inner ℂ v (U g v) = (a g : ℂ) := by
    rw [← spectralFourier_dualVectorSpectralMeasure, hv, spectralFourier, integral_dirac]
    rfl
  have hone : inner ℂ v v = 1 := by simpa using hcoeff 1
  refine ⟨a, v, ?_, ?_⟩
  · intro he
    rw [he, inner_zero_left] at hone
    exact zero_ne_one hone
  intro g
  let c := (a g : ℂ)
  have hc : conj c * c = 1 := by
    rw [mul_comm, Complex.mul_conj, ← Complex.sq_norm]
    simp [c, Circle.norm_coe]
  have hV : inner ℂ (U g v) (U g v) = 1 := ((U g).inner_map_map v v).trans hone
  have h₁ : inner ℂ (c • v) (U g v) = 1 := by rw [inner_smul_left, hcoeff, hc]
  have h₂ : inner ℂ (U g v) (c • v) = 1 := by
    rw [← inner_conj_symm, h₁, map_one]
  have h₃ : inner ℂ (c • v) (c • v) = 1 := by
    rw [inner_smul_left, inner_smul_right, hone, mul_one, hc]
  have hzero : inner ℂ (U g v - c • v) (U g v - c • v) = 0 := by
    simp only [inner_sub_left, inner_sub_right, hV, h₁, h₂, h₃, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

end Mixing
end
end

/-! ## Mixing.ChaconWeakMixing -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/








/-! # Weak mixing of the explicit Chacon transformation -/

section

open MeasureTheory Filter Set
open scoped Classical ENNReal

namespace Mixing

private theorem cast_chacon_eigencharacter_pow (χ : Multiplicative ℤ →* Circle) (m : ℕ) :
    (χ (Multiplicative.ofAdd (m : ℤ)) : ℂ) =
      (χ (Multiplicative.ofAdd (1 : ℤ)) : ℂ)^m := by
  have he : Multiplicative.ofAdd (m : ℤ) = (Multiplicative.ofAdd (1 : ℤ))^m := by
    change (m : ℤ) = m • (1 : ℤ)
    simp
  rw [he, map_pow, Circle.coe_pow]

private theorem ae_chaconTower_eigen_on_bottom
    (χ : Multiplicative ℤ →* Circle) (v : Lp ℂ 2 chaconTowerSystem.measure)
    (hEig : ∀ g, chaconTowerSystem.koopmanRep g v = (χ g : ℂ) • v) :
    ∀ᵐ x ∂chaconOdometerMeasure, ∀ m : ℕ,
      v (chaconTowerSystem.act (Multiplicative.ofAdd (m : ℤ)) (x, false)) =
        (χ (Multiplicative.ofAdd (1 : ℤ)) : ℂ)^m * v (x, false) := by
  apply ae_all_iff.mpr
  intro m
  let g := Multiplicative.ofAdd (m : ℤ)
  let z := (χ (Multiplicative.ofAdd (1 : ℤ)) : ℂ)^m
  have hv := (Lp.stronglyMeasurable v).measurable
  have hm : MeasurableSet {w | v (chaconTowerSystem.act g w) = z * v w} :=
    measurableSet_eq_fun (hv.comp (chaconTowerSystem.preserves g).measurable) (measurable_const.mul hv)
  apply ae_chaconTower_bottom hm
  have he : chaconTowerSystem.koopmanRep g v =ᵐ[chaconTowerSystem.measure]
      v ∘ chaconTowerSystem.act g :=
    Lp.coeFn_compMeasurePreserving v (chaconTowerSystem.preserves g)
  rw [hEig, cast_chacon_eigencharacter_pow χ m] at he
  exact he.symm.trans ((Lp.coeFn_smul z v).mono (fun w hw ↦ by
    change (z • v : Lp ℂ 2 chaconTowerSystem.measure) w = z * v w
    exact hw))

private theorem ae_chaconTower_const_of_bottom
    (v : Lp ℂ 2 chaconTowerSystem.measure) (z a : ℂ) (ha : z * a = a)
    (hStep : ∀ᵐ x ∂chaconOdometerMeasure,
      v (chaconTowerSystem.act (Multiplicative.ofAdd 1) (x, false)) = z * v (x, false))
    (hB : ∀ᵐ x ∂chaconOdometerMeasure, v (x, false) = a) :
    ∀ᵐ w ∂chaconTowerSystem.measure, v w = a := by
  have hm : MeasurableSet {w | v w = a} :=
    measurableSet_eq_fun (Lp.stronglyMeasurable v).measurable measurable_const
  apply ae_chaconTower_of_bottom_and_top hm hB
  filter_upwards [ae_restrict_mem chaconSpacer_measurable,
    hStep.filter_mono (ae_mono Measure.restrict_le_self),
    hB.filter_mono (ae_mono Measure.restrict_le_self)] with x hx hs hb
  rw [chaconTower_bottom_step, ite_eq_left hx, hb, ha] at hs
  exact hs

/-- The actual classical Chacon tower is weakly mixing. -/
theorem chaconTower_isWeaklyMixing : IsWeaklyMixing chaconTowerSystem.koopmanZeroRep := by
  let : Countable (Multiplicative ℤ) := by
    change Countable ℤ
    infer_instance
  by_contra h
  obtain ⟨χ, v, hv, hEig⟩ := exists_eigenvector_of_not_isWeaklyMixing chaconTowerSystem.koopmanZeroRep h
  let V : Lp ℂ 2 chaconTowerSystem.measure := (v : Lp ℂ 2 chaconTowerSystem.measure)
  let f : ChaconOdometer → ℂ := fun x ↦ V (x, false)
  let z := (χ (Multiplicative.ofAdd (1 : ℤ)) : ℂ)
  have hz : ‖z‖ = 1 := Circle.norm_coe _
  have hFV : Measurable f :=
    (Lp.stronglyMeasurable V).measurable.comp (measurable_id.prodMk measurable_const)
  have hfInt : Integrable f chaconOdometerMeasure :=
    (memLp_chaconTower_bottom (Lp.memLp V)).integrable (by norm_num)
  have hb := ae_chaconTower_eigen_on_bottom χ V fun g ↦ congrArg Subtype.val (hEig g)
  have hCycle (m : ℕ) : ∀ᵐ x ∂chaconOdometerMeasure,
      f (x + (m : ChaconOdometer)) = z^(chaconReturnSum m x) * f x := by
    filter_upwards [hb] with x hx
    have hR := hx (chaconReturnSum m x)
    rw [chaconTower_return_action] at hR
    exact hR
  have hStep : ∀ᵐ x ∂chaconOdometerMeasure,
      V (chaconTowerSystem.act (Multiplicative.ofAdd 1) (x, false)) = z * V (x, false) := by
    filter_upwards [hb] with x hx
    simpa only [pow_one, Nat.cast_one, z] using hx 1
  have hAbsInv : (fun x ↦ ‖f x‖) ∘ chaconOdometerStep =ᵐ[chaconOdometerMeasure]
      (fun x ↦ ‖f x‖) := by
    filter_upwards [hCycle 1] with x hx
    change ‖f (x + 1)‖ = ‖f x‖
    rw [show f (x + 1) = z^(chaconReturnSum 1 x) * f x by simpa only [Nat.cast_one] using hx,
      norm_mul, norm_pow, hz, one_pow, one_mul]
  obtain ⟨c, hc⟩ := chaconOdometerStep_ergodic.ae_eq_const_of_ae_eq_comp₀ hFV.norm.nullMeasurable hAbsInv
  have hcPos : 0 < c := by
    obtain ⟨x, hx⟩ := hc.exists
    change ‖f x‖ = c at hx
    have hcNonneg : 0 ≤ c := hx ▸ norm_nonneg (f x)
    refine lt_of_le_of_ne' hcNonneg ?_
    intro hc₀
    have hf₀ : ∀ᵐ x ∂chaconOdometerMeasure, f x = 0 := by
      filter_upwards [hc] with x hx
      exact norm_eq_zero.mp (hx.trans hc₀)
    have hV₀ := ae_chaconTower_const_of_bottom V z 0 (mul_zero z) hStep hf₀
    have hV₀' : V =ᵐ[chaconTowerSystem.measure] (0 : ChaconOdometer × Bool → ℂ) := hV₀
    apply hv
    apply Subtype.ext
    exact Lp.ext (hV₀'.trans (Lp.coeFn_zero ℂ 2 chaconTowerSystem.measure).symm)
  have hz₁ := chacon_cycle_eigenvalue_eq_one f hfInt c hcPos hc z hz hCycle
  have hFInv : f ∘ chaconOdometerStep =ᵐ[chaconOdometerMeasure] f := by
    filter_upwards [hCycle 1] with x hx
    change f (x + 1) = f x
    simpa only [hz₁, one_pow, one_mul, Nat.cast_one] using hx
  obtain ⟨a, ha⟩ := chaconOdometerStep_ergodic.ae_eq_const_of_ae_eq_comp₀ hFV.nullMeasurable hFInv
  have hV := ae_chaconTower_const_of_bottom V z a (by rw [hz₁, one_mul]) hStep ha
  have hInt : (∫ w, V w ∂chaconTowerSystem.measure) = 0 :=
    (mem_meanZero_iff_integral _ _).mp v.property
  have ha₀ : a = 0 := by
    rw [integral_congr_ae hV] at hInt
    simpa using hInt
  apply hv
  apply Subtype.ext
  have hV₀ : V =ᵐ[chaconTowerSystem.measure] (0 : ChaconOdometer × Bool → ℂ) :=
    hV.mono fun _ hw ↦ hw.trans ha₀
  exact Lp.ext (hV₀.trans (Lp.coeFn_zero ℂ 2 chaconTowerSystem.measure).symm)

end Mixing
end

/-! ## Mixing.ChaconWeakLimitRecursion -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/







/-!
# The spacer cocycle in the polynomial weak limits of Chacon's automorphism

The identities below use the actual spacer set of `chaconTowerSystem`. The
polynomial recursion is Theorem 3.3 of Janvresse, Prikhod’ko, de la Rue and
Ryzhikov, arXiv:1301.2904.
-/

section

open MeasureTheory MeasureTheory.Measure Polynomial Set
open scoped Classical ENNReal

namespace Mixing

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- The zero-or-one spacer function of the Chacon tower. -/
noncomputable def chaconSpacerBit (x : ChaconOdometer) : ℕ :=
  if x ∈ chaconSpacer then 1 else 0

private theorem chaconSpacer_divides (x : ChaconOdometer) :
    x ∈ chaconSpacer ↔ ∃ n : ℕ, (3 : ChaconOdometer) ^ (n + 1) ∣ x + 1 - 2 * 3^n := by
  simp only [chaconSpacer, mem_iUnion, mem_ofPred_eq]
  refine exists_congr fun n ↦ ?_
  rw [PadicInt.norm_le_pow_iff_mem_span_pow (p := 3) _ (n+1), Ideal.mem_span_singleton, Nat.cast_ofNat]

theorem chaconSpacerBit_three_mul (x : ChaconOdometer) :
    chaconSpacerBit (3*x) = 0 := by
  have hs : (3*x : ChaconOdometer) ∉ chaconSpacer := by
    intro hx
    obtain ⟨n, hn⟩ := (chaconSpacer_divides _).mp hx
    have h := (dvd_pow_self (3 : ChaconOdometer) (by omega : n + 1 ≠ 0)).trans hn
    have hr : PadicInt.toZModPow (p := 3) 1 (3*x + 1 - 2*3^n) = 0 := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton, pow_one]
      exact h
    rw [map_sub, map_add, map_mul, map_ofNat, map_one, map_mul, map_ofNat, map_pow, map_ofNat] at hr
    change (0 : ZMod 3) * _ + 1 - 2 * 0^n = 0 at hr
    cases n with
    | zero =>
      simp only [zero_mul, zero_add, pow_zero, mul_one] at hr
      exact (by decide : (1:ZMod 3) - 2 ≠ 0) hr
    | succ n => simp at hr
  exact ite_eq_right_iff.mpr fun h => (hs h).elim

theorem chaconSpacerBit_three_mul_add_one (x : ChaconOdometer) :
    chaconSpacerBit (3*x+1) = 1 := by
  have hs : (3*x + 1 : ChaconOdometer) ∈ chaconSpacer := by
    refine (chaconSpacer_divides _).mpr ⟨0, ?_⟩
    rw [show (3*x+1+1-2*3^0 : ChaconOdometer) = 3*x by ring]
    exact dvd_mul_right _ _
  simp only [chaconSpacerBit, hs, ite_true]

theorem chaconSpacerBit_three_mul_add_two (x : ChaconOdometer) :
    chaconSpacerBit (3*x+2) = chaconSpacerBit x := by
  have hs : (3*x + 2 : ChaconOdometer) ∈ chaconSpacer ↔ x ∈ chaconSpacer := by
    rw [chaconSpacer_divides, chaconSpacer_divides]
    constructor
    · rintro ⟨n, hn⟩
      cases n with
      | zero =>
        have hr : PadicInt.toZModPow (p := 3) 1 (3*x+2+1-2*3^0) = 0 := by
          rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
          exact hn
        simp only [pow_zero, mul_one, map_sub, map_add, map_mul, map_one, map_ofNat] at hr
        change (0 : ZMod 3) * _ + 2 + 1 - 2 = 0 at hr
        norm_num at hr
      | succ n =>
        rw [show (3*x+2+1-2*3^(n+1) : ChaconOdometer) = 3*(x+1-2*3^n) by ring,
          pow_succ' (3 : ChaconOdometer) (n+1)] at hn
        exact ⟨n, (mul_dvd_mul_iff_left (by norm_num : (3 : ChaconOdometer) ≠ 0)).mp hn⟩
    · rintro ⟨n, hn⟩
      refine ⟨n+1, ?_⟩
      rw [show (3*x+2+1-2*3^(n+1) : ChaconOdometer) = 3*(x+1-2*3^n) by ring,
        pow_succ' (3 : ChaconOdometer) (n+1)]
      exact mul_dvd_mul_left _ hn
  unfold chaconSpacerBit
  rw [hs]

/-- The number of spacers crossed in the first `m` odometer steps. -/
noncomputable def chaconSpacerCount (m : ℕ) (x : ChaconOdometer) : ℕ :=
  ∑ j : Fin m, chaconSpacerBit (x + (j.val : ChaconOdometer))

theorem chaconReturnSum_eq_add_spacerCount (m : ℕ) (x : ChaconOdometer) :
    chaconReturnSum m x = m + chaconSpacerCount m x := rfl

theorem chaconSpacerCount_succ (m : ℕ) (x : ChaconOdometer) :
    chaconSpacerCount (m+1) x = chaconSpacerBit x + chaconSpacerCount m (x+1) := by
  rw [chaconSpacerCount, Fin.sum_univ_succ, chaconSpacerCount]
  simp only [Fin.val_zero, Nat.cast_zero, add_zero, Fin.val_succ, Nat.cast_add,
    Nat.cast_one]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  ring

theorem chaconSpacerCount_add (m n : ℕ) (x : ChaconOdometer) :
    chaconSpacerCount (m+n) x = chaconSpacerCount m x +
      chaconSpacerCount n (x + (m : ChaconOdometer)) := by
  induction m generalizing x with
  | zero =>
    rw [zero_add, Nat.cast_zero, add_zero]
    have hzero : chaconSpacerCount 0 x = 0 := by simp [chaconSpacerCount]
    rw [hzero, zero_add]
  | succ m hm =>
    rw [show m+1+n = m+n+1 by omega, chaconSpacerCount_succ, hm,
      chaconSpacerCount_succ]
    rw [show (x+1+(m : ChaconOdometer)) = x + ((m+1 : ℕ) : ChaconOdometer) by
      push_cast
      ring]
    omega

private theorem chaconSpacerCount_three0 (m : ℕ) (x : ChaconOdometer) :
    chaconSpacerCount (3*m) (3*x) = m + chaconSpacerCount m x := by
  induction m generalizing x with
  | zero => simp [chaconSpacerCount]
  | succ m hm =>
    rw [show 3*(m+1) = 3*m+1+1+1 by omega, chaconSpacerCount_succ,
      chaconSpacerCount_succ, chaconSpacerCount_succ, chaconSpacerBit_three_mul,
      chaconSpacerBit_three_mul_add_one,
      show (3*x+1+1 : ChaconOdometer) = 3*x+2 by ring,
      chaconSpacerBit_three_mul_add_two,
      show (3*x+2+1 : ChaconOdometer) = 3*(x+1) by ring, hm,
      chaconSpacerCount_succ]
    omega

private theorem chaconSpacerCount_three1 (m : ℕ) (x : ChaconOdometer) :
    chaconSpacerCount (3*m) (3*x+1) = m + chaconSpacerCount m x := by
  induction m generalizing x with
  | zero => simp [chaconSpacerCount]
  | succ m hm =>
    rw [show 3*(m+1) = 3*m+1+1+1 by omega, chaconSpacerCount_succ,
      chaconSpacerCount_succ, chaconSpacerCount_succ, chaconSpacerBit_three_mul_add_one,
      show (3*x+1+1 : ChaconOdometer) = 3*x+2 by ring,
      chaconSpacerBit_three_mul_add_two,
      show (3*x+2+1 : ChaconOdometer) = 3*(x+1) by ring, chaconSpacerBit_three_mul, hm,
      chaconSpacerCount_succ]
    omega

private theorem chaconSpacerCount_three2 (m : ℕ) (x : ChaconOdometer) :
    chaconSpacerCount (3*m) (3*x+2) = m + chaconSpacerCount m x := by
  induction m generalizing x with
  | zero => simp [chaconSpacerCount]
  | succ m hm =>
    rw [show 3*(m+1) = 3*m+1+1+1 by omega, chaconSpacerCount_succ,
      chaconSpacerCount_succ, chaconSpacerCount_succ, chaconSpacerBit_three_mul_add_two,
      show (3*x+2+1 : ChaconOdometer) = 3*(x+1) by ring,
      chaconSpacerBit_three_mul, chaconSpacerBit_three_mul_add_one,
      show (3*(x+1)+1+1 : ChaconOdometer) = 3*(x+1)+2 by ring,
      hm, chaconSpacerCount_succ]
    omega

/-- In every complete block of three, the two nonrecursive digits contribute one. -/
theorem chaconSpacerCount_three (m : ℕ) (r : Fin 3) (x : ChaconOdometer) :
    chaconSpacerCount (3*m) (3*x+(r.val : ChaconOdometer)) = m + chaconSpacerCount m x := by
  fin_cases r
  · simpa using chaconSpacerCount_three0 m x
  · exact chaconSpacerCount_three1 m x
  · exact chaconSpacerCount_three2 m x

theorem chaconSpacerCount_three_add_one (m : ℕ) (x : ChaconOdometer) :
    chaconSpacerCount (3*m+1) (3*x) = m + chaconSpacerCount m x ∧
      chaconSpacerCount (3*m+1) (3*x+1) = m + 1 + chaconSpacerCount m x ∧
      chaconSpacerCount (3*m+1) (3*x+2) = m + chaconSpacerCount (m+1) x := by
  refine ⟨?_, ?_, ?_⟩
  · rw [chaconSpacerCount_succ, chaconSpacerBit_three_mul, chaconSpacerCount_three1, zero_add]
  · rw [chaconSpacerCount_succ, chaconSpacerBit_three_mul_add_one,
      show (3*x+1+1 : ChaconOdometer) = 3*x+2 by ring, chaconSpacerCount_three2]
    omega
  · rw [chaconSpacerCount_succ, chaconSpacerBit_three_mul_add_two,
      show (3*x+2+1 : ChaconOdometer) = 3*(x+1) by ring, chaconSpacerCount_three0,
      chaconSpacerCount_succ]
    omega

theorem chaconSpacerCount_three_add_two (m : ℕ) (x : ChaconOdometer) :
    chaconSpacerCount (3*m+2) (3*x) = m + 1 + chaconSpacerCount m x ∧
      chaconSpacerCount (3*m+2) (3*x+1) = m + 1 + chaconSpacerCount (m+1) x ∧
      chaconSpacerCount (3*m+2) (3*x+2) = m + chaconSpacerCount (m+1) x := by
  refine ⟨?_, ?_, ?_⟩
  · rw [chaconSpacerCount_succ, chaconSpacerBit_three_mul, (chaconSpacerCount_three_add_one m x).2.1,
      zero_add]
  · rw [chaconSpacerCount_succ, chaconSpacerBit_three_mul_add_one,
      show (3*x+1+1 : ChaconOdometer) = 3*x+2 by ring, (chaconSpacerCount_three_add_one m x).2.2]
    omega
  · rw [chaconSpacerCount_succ, chaconSpacerBit_three_mul_add_two,
      show (3*x+2+1 : ChaconOdometer) = 3*(x+1) by ring, (chaconSpacerCount_three_add_one m (x+1)).1,
      chaconSpacerCount_succ]
    omega

/-- The three affine digit branches prepend 0, 1, or 2 to an odometer tail. -/
noncomputable def chaconDigitBranch (r : ℕ) (x : ChaconOdometer) : ChaconOdometer := 3*x+r

theorem measurable_chaconDigitBranch (r : ℕ) : Measurable (chaconDigitBranch r) := by
  unfold chaconDigitBranch
  fun_prop

private theorem exists_chaconDigitBranch (a : ChaconOdometer) :
    ∃ (r : Fin 3) (x : ChaconOdometer), chaconDigitBranch r.val x = a := by
  let z : ZMod 3 := PadicInt.toZModPow (p := 3) 1 a
  have h : PadicInt.toZModPow (p := 3) 1 (a - (z.val : ChaconOdometer)) = 0 := by
    rw [map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton, pow_one] at h
  have h₃ : (3 : ChaconOdometer) ∣ a - (z.val : ChaconOdometer) := by simpa using h
  obtain ⟨x, hx⟩ := h₃
  exact ⟨⟨z.val, ZMod.val_lt z⟩, x, (eq_sub_iff_add_eq.mp hx.symm)⟩

private theorem map_chaconDigitBranch_translate (r s : ℕ) (x : ChaconOdometer) :
    ((chaconOdometerMeasure.map (chaconDigitBranch r)).map
      (fun y ↦ chaconDigitBranch s x + y)) = chaconOdometerMeasure.map (chaconDigitBranch (r+s)) := by
  have hmeas : Measurable (fun y ↦ chaconDigitBranch s x + y) := measurable_const.add measurable_id
  rw [Measure.map_map hmeas (measurable_chaconDigitBranch r)]
  have hx := chaconOdometer_translate_preserving x
  nth_rw 2 [← hx.map_eq]
  rw [Measure.map_map (measurable_chaconDigitBranch _) hx.measurable]
  congr 1
  funext y
  simp only [Function.comp_apply, chaconDigitBranch, Nat.cast_add]
  ring

private theorem map_chaconDigitBranch_add_three (r : ℕ) :
    chaconOdometerMeasure.map (chaconDigitBranch (r+3)) =
      chaconOdometerMeasure.map (chaconDigitBranch r) := by
  have hx := chaconOdometer_translate_preserving 1
  nth_rw 2 [← hx.map_eq]
  rw [Measure.map_map (measurable_chaconDigitBranch _) hx.measurable]
  congr 1
  funext y
  simp only [Function.comp_apply, chaconDigitBranch, Nat.cast_add, Nat.cast_ofNat]
  ring

/-- Prepending an independent uniform ternary digit to a Haar-distributed tail
leaves Haar probability unchanged. -/
theorem chaconOdometerMeasure_digitBranch_decomposition :
    chaconOdometerMeasure = (1/3 : ℝ≥0∞) •
      (chaconOdometerMeasure.map (chaconDigitBranch 0) +
       chaconOdometerMeasure.map (chaconDigitBranch 1) +
       chaconOdometerMeasure.map (chaconDigitBranch 2)) := by
  let D r := chaconOdometerMeasure.map (chaconDigitBranch r)
  let ν : Measure ChaconOdometer := (1/3 : ℝ≥0∞) • (D 0 + D 1 + D 2)
  change _ = ν
  have hu (r : ℕ) : D r univ = 1 := by
    simp [D, Measure.map_apply (measurable_chaconDigitBranch r) MeasurableSet.univ]
  have hν : IsProbabilityMeasure ν := by
    constructor
    change (1/3 : ℝ≥0∞) * (D 0 univ + D 1 univ + D 2 univ) = 1
    simp only [hu]
    rw [show (1+1+1 : ℝ≥0∞) = 3 by norm_num, one_div,
      ENNReal.inv_mul_cancel (by norm_num) (by simp)]
  have hInv : IsAddLeftInvariant ν := by
    constructor
    intro a
    obtain ⟨r, x, rfl⟩ := exists_chaconDigitBranch a
    have hmeas : Measurable (fun y ↦ chaconDigitBranch r.val x + y) := measurable_const.add measurable_id
    have hmaps (s : ℕ) : (D s).map (fun y ↦ chaconDigitBranch r.val x + y) = D (s+r.val) :=
      map_chaconDigitBranch_translate s r.val x
    have hrec (s : ℕ) : D (s+3) = D s := map_chaconDigitBranch_add_three s
    unfold ν
    rw [Measure.map_smul (1/3 : ℝ≥0∞) hmeas.aemeasurable, Measure.map_add _ _ hmeas,
      Measure.map_add _ _ hmeas, hmaps, hmaps, hmaps]
    congr 1
    fin_cases r
    · rfl
    · change D 1 + D 2 + D (0+3) = _
      rw [hrec]
      ac_rfl
    · change D 2 + D (0+3) + D (1+3) = _
      rw [hrec, hrec]
      ac_rfl
  let : IsAddHaarMeasure ν := isAddHaarMeasure_of_isCompact_nonempty_interior ν univ
    isCompact_univ (by simp) (by simp) (by simp)
  exact isAddHaarMeasure_eq_of_isProbabilityMeasure _ _

theorem measurable_chaconSpacerCount (m : ℕ) : Measurable (chaconSpacerCount m) := by
  have hbit : Measurable chaconSpacerBit :=
    measurable_const.piecewise chaconSpacer_measurable measurable_const
  exact Finset.measurable_sum _ fun j _ ↦ hbit.comp (measurable_id.add measurable_const)

theorem chaconSpacerCount_le (m : ℕ) (x : ChaconOdometer) : chaconSpacerCount m x ≤ m := by
  calc
    chaconSpacerCount m x ≤ ∑ _ : Fin m, (1 : ℕ) :=
      Finset.sum_le_sum fun j _ ↦ by unfold chaconSpacerBit; split <;> omega
    _ = m := by simp

/-- The Chacon polynomial whose coefficient at `k` is the probability of
crossing `k` spacers in `m` successive odometer steps. -/
noncomputable def chaconPolynomial (m : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (m+1),
    C (chaconOdometerMeasure.real {x | chaconSpacerCount m x = k}) * X^k

private theorem spacerWeight_eq_sum (m : ℕ) (z : ℝ) :
    (fun x ↦ z ^ chaconSpacerCount m x) = fun x ↦
      ∑ k ∈ Finset.range (m+1), {y | chaconSpacerCount m y = k}.indicator (fun _ ↦ z^k) x := by
  funext x
  have h := chaconSpacerCount_le m x
  simp only [Set.indicator, mem_ofPred_eq, Finset.sum_ite_eq (a := chaconSpacerCount m x),
    Finset.mem_range, Nat.lt_succ_iff.mpr h, ite_true]

private theorem integrable_spacerWeight (m : ℕ) (z : ℝ) (μ : Measure ChaconOdometer)
    [IsFiniteMeasure μ] : Integrable (fun x ↦ z ^ chaconSpacerCount m x) μ := by
  rw [spacerWeight_eq_sum]
  exact integrable_finsetSum _ fun k _ ↦ (integrable_const (z^k)).indicator
    ((measurable_chaconSpacerCount m) (measurableSet_singleton k))

theorem chaconPolynomial_eval (m : ℕ) (z : ℝ) :
    (chaconPolynomial m).eval z = ∫ x, z ^ chaconSpacerCount m x ∂chaconOdometerMeasure := by
  rw [spacerWeight_eq_sum, integral_finsetSum]
  · simp only [chaconPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    exact Finset.sum_congr rfl fun k _ ↦
      (integral_indicator_const _ ((measurable_chaconSpacerCount m) (measurableSet_singleton k))).symm
  · exact fun k _ ↦ (integrable_const (z^k)).indicator
      ((measurable_chaconSpacerCount m) (measurableSet_singleton k))

private theorem chaconPolynomial_eval_digit_split (m : ℕ) (z : ℝ) :
    (chaconPolynomial m).eval z = (1/3) *
      ((∫ x, z ^ chaconSpacerCount m (chaconDigitBranch 0 x) ∂chaconOdometerMeasure) +
       (∫ x, z ^ chaconSpacerCount m (chaconDigitBranch 1 x) ∂chaconOdometerMeasure) +
       (∫ x, z ^ chaconSpacerCount m (chaconDigitBranch 2 x) ∂chaconOdometerMeasure)) := by
  let f (x : ChaconOdometer) := z ^ chaconSpacerCount m x
  let D r := chaconOdometerMeasure.map (chaconDigitBranch r)
  rw [chaconPolynomial_eval]
  change (∫ x, f x ∂chaconOdometerMeasure) = _
  conv_lhs => rw [chaconOdometerMeasure_digitBranch_decomposition]
  rw [integral_smul_measure]
  have hg (r : ℕ) : Integrable f (D r) := integrable_spacerWeight m z (D r)
  change ((1/3 : ℝ≥0∞).toReal) * (∫ x, f x ∂(D 0 + D 1 + D 2)) = _
  rw [integral_add_measure ((hg 0).add_measure (hg 1)) (hg 2), integral_add_measure (hg 0) (hg 1)]
  have hm (r : ℕ) : (∫ x, f x ∂(D r)) =
      ∫ x, f (chaconDigitBranch r x) ∂chaconOdometerMeasure :=
    integral_map (measurable_chaconDigitBranch r).aemeasurable (hg r).aestronglyMeasurable
  rw [hm 0, hm 1, hm 2, ENNReal.toReal_div]
  norm_num [f]

/-- Janvresse–Prikhod’ko–de la Rue–Ryzhikov, Theorem 3.3, first recurrence. -/
theorem chaconPolynomial_three (m : ℕ) : chaconPolynomial (3*m) = X^m * chaconPolynomial m := by
  apply Polynomial.funext
  intro z
  rw [chaconPolynomial_eval_digit_split]
  simp only [chaconDigitBranch, Nat.cast_zero, add_zero, Nat.cast_one, Nat.cast_ofNat,
    chaconSpacerCount_three0, chaconSpacerCount_three1, chaconSpacerCount_three2, pow_add, integral_const_mul,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, chaconPolynomial_eval]
  ring

/-- Janvresse–Prikhod’ko–de la Rue–Ryzhikov, Theorem 3.3, second recurrence. -/
theorem chaconPolynomial_three_add_one (m : ℕ) :
    chaconPolynomial (3*m+1) =
      C (1/3 : ℝ) * X^m * ((1 + X) * chaconPolynomial m + chaconPolynomial (m+1)) := by
  apply Polynomial.funext
  intro z
  rw [chaconPolynomial_eval_digit_split]
  simp only [chaconDigitBranch, Nat.cast_zero, add_zero, Nat.cast_one, Nat.cast_ofNat,
    fun x ↦ (chaconSpacerCount_three_add_one m x).1,
    fun x ↦ (chaconSpacerCount_three_add_one m x).2.1,
    fun x ↦ (chaconSpacerCount_three_add_one m x).2.2,
    pow_add, pow_one, integral_const_mul, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_X, chaconPolynomial_eval]
  ring

/-- Janvresse–Prikhod’ko–de la Rue–Ryzhikov, Theorem 3.3, third recurrence. -/
theorem chaconPolynomial_three_add_two (m : ℕ) :
    chaconPolynomial (3*m+2) =
      C (1/3 : ℝ) * X^m * (X * chaconPolynomial m + (1 + X) * chaconPolynomial (m+1)) := by
  apply Polynomial.funext
  intro z
  rw [chaconPolynomial_eval_digit_split]
  simp only [chaconDigitBranch, Nat.cast_zero, add_zero, Nat.cast_one, Nat.cast_ofNat,
    fun x ↦ (chaconSpacerCount_three_add_two m x).1,
    fun x ↦ (chaconSpacerCount_three_add_two m x).2.1,
    fun x ↦ (chaconSpacerCount_three_add_two m x).2.2,
    pow_add, pow_one, integral_const_mul, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_X, chaconPolynomial_eval]
  ring

theorem chaconPolynomial_eval_one (m : ℕ) : (chaconPolynomial m).eval 1 = 1 := by
  simp [chaconPolynomial_eval]

theorem chaconPolynomial_ne_zero (m : ℕ) : chaconPolynomial m ≠ 0 := by
  intro h
  have he := chaconPolynomial_eval_one m
  rw [h, Polynomial.eval_zero] at he
  exact zero_ne_one he

theorem chaconPolynomial_zero : chaconPolynomial 0 = 1 := by
  apply Polynomial.funext
  intro z
  simp [chaconPolynomial_eval, chaconSpacerCount]

theorem chaconPolynomial_one : chaconPolynomial 1 = C (1/2 : ℝ) * (1 + X) := by
  apply Polynomial.funext
  intro z
  have h := congrArg (Polynomial.eval z) (chaconPolynomial_three_add_one 0)
  norm_num [chaconPolynomial_zero] at h ⊢
  linarith

end Mixing
end

/-! ## Mixing.ChaconTowerClock -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/




/-! # Return times at every cutting-and-stacking scale of Chacon's tower -/

section

open MeasureTheory MeasureTheory.Measure Set
open scoped Classical ENNReal

namespace Mixing

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- The height after `n` cuts into three and one additional middle spacer. -/
def chaconTowerHeight : ℕ → ℕ
  | 0 => 1
  | n+1 => 3 * chaconTowerHeight n + 1

theorem chaconTowerHeight_twice_add_one (n : ℕ) :
    2 * chaconTowerHeight n + 1 = 3^(n+1) := by
  induction n with
  | zero => rfl
  | succ n hn =>
    rw [chaconTowerHeight, pow_succ (3 : ℕ) (n+1), ← hn]
    omega

/-- Number of steps to advance `3^n*m` odometer positions from a specified
low-digit cylinder. The excess over `m` copies of the nominal tower height
is the same spacer cocycle on the high-digit tail. -/
theorem chaconReturnSum_at_height (n m r : ℕ) (hr : r < 3^n) (x : ChaconOdometer) :
    chaconReturnSum (3^n*m) (3^n*x+r) =
      m * chaconTowerHeight n + chaconSpacerCount m x := by
  induction n generalizing r x with
  | zero =>
    have hr' : r = 0 := by simpa using hr
    subst r
    simp [chaconTowerHeight, chaconReturnSum_eq_add_spacerCount]
  | succ n hn =>
    let d : Fin 3 := ⟨r % 3, Nat.mod_lt _ (by decide)⟩
    have hq : r / 3 < 3^n :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).mpr (by simpa only [pow_succ] using hr)
    have hrq : (3^ (n+1)*x+(r : ChaconOdometer)) =
        3*(3^n*x+((r/3 : ℕ) : ChaconOdometer))+(d.val : ChaconOdometer) := by
      have h : ((r : ℕ) : ChaconOdometer) = 3*((r/3 : ℕ) : ChaconOdometer) + ((r%3 : ℕ) : ChaconOdometer) := by
        exact_mod_cast (Nat.div_add_mod r 3).symm
      rw [pow_succ' (3 : ChaconOdometer), h]
      change _ = 3*(3^n*x+((r/3 : ℕ) : ChaconOdometer))+((r%3 : ℕ) : ChaconOdometer)
      ring
    have hi := hn (r/3) hq x
    rw [chaconReturnSum_eq_add_spacerCount] at hi ⊢
    have ht := congrArg (fun t : ℕ ↦ t*m) (chaconTowerHeight_twice_add_one n)
    rw [pow_succ' (3 : ℕ) n, add_mul, mul_assoc, one_mul, mul_assoc] at ht
    rw [pow_succ' (3 : ℕ) n, mul_assoc, hrq, chaconSpacerCount_three, chaconTowerHeight]
    rw [show m * (3 * chaconTowerHeight n + 1) = 3 * (chaconTowerHeight n * m) + m by ring]
    rw [Nat.mul_comm m (chaconTowerHeight n)] at hi
    omega

/-- The actual tower transformation at a multiple of a tower height. -/
theorem chaconTower_action_at_height (n m r : ℕ) (hr : r < 3^n) (x : ChaconOdometer) :
    chaconTowerSystem.act (Multiplicative.ofAdd (m*chaconTowerHeight n : ℕ)) (3^n*x+r, false) =
      chaconTowerSystem.act (Multiplicative.ofAdd (-(chaconSpacerCount m x : ℤ)))
        (3^n*(x+m)+r, false) := by
  have ha := chaconTower_return_action (3^n*m) (3^n*x+r)
  rw [chaconReturnSum_at_height n m r hr x] at ha
  have hsum : Multiplicative.ofAdd (((m * chaconTowerHeight n + chaconSpacerCount m x : ℕ)) : ℤ) =
      Multiplicative.ofAdd (chaconSpacerCount m x : ℤ) *
        Multiplicative.ofAdd (↑(m * chaconTowerHeight n) : ℤ) := by
    change (↑(m * chaconTowerHeight n + chaconSpacerCount m x) : ℤ) =
      ↑(chaconSpacerCount m x) + ↑(m * chaconTowerHeight n)
    push_cast
    ring
  rw [hsum, chaconTowerSystem.act_mul] at ha
  have h := congrArg (chaconTowerSystem.act (Multiplicative.ofAdd (-(chaconSpacerCount m x : ℤ)))) ha
  change (chaconTowerSystem.act (Multiplicative.ofAdd (-(chaconSpacerCount m x : ℤ))) ∘
    chaconTowerSystem.act (Multiplicative.ofAdd (chaconSpacerCount m x : ℤ))) _ =
      chaconTowerSystem.act _ _ at h
  rw [← chaconTowerSystem.act_mul] at h
  have hid : Multiplicative.ofAdd (-(chaconSpacerCount m x : ℤ)) *
      Multiplicative.ofAdd (chaconSpacerCount m x : ℤ) = 1 := by
    change -(chaconSpacerCount m x : ℤ) + chaconSpacerCount m x = 0
    omega
  rw [hid, chaconTowerSystem.act_one, id_eq] at h
  have hx : (3^n*x+(r : ChaconOdometer) + ((3^n*m : ℕ) : ChaconOdometer)) =
      3^n*(x+m)+r := by
    push_cast
    ring
  rwa [hx] at h

end Mixing
end

/-! ## Mixing.ChaconTailHaar -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/





/-! # Haar disintegration by any finite prefix of the ternary odometer -/

section

open MeasureTheory MeasureTheory.Measure Filter Set
open scoped Classical ENNReal Topology

namespace Mixing

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Prepend the residue `r` to the odometer tail at scale `3^n`. -/
noncomputable def chaconScaleBranch (n r : ℕ) (x : ChaconOdometer) : ChaconOdometer :=
  (3 : ChaconOdometer)^n*x+r

theorem measurable_chaconScaleBranch (n r : ℕ) : Measurable (chaconScaleBranch n r) := by
  unfold chaconScaleBranch
  fun_prop

theorem exists_chaconScaleBranch (n : ℕ) (a : ChaconOdometer) :
    ∃ (r : ZMod (3^n)) (x : ChaconOdometer), chaconScaleBranch n r.val x = a := by
  let z := PadicInt.toZModPow (p := 3) n a
  have h : PadicInt.toZModPow (p := 3) n (a - (z.val : ChaconOdometer)) = 0 := by
    rw [map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton, Nat.cast_ofNat] at h
  obtain ⟨x, hx⟩ := h
  exact ⟨z, x, eq_sub_iff_add_eq.mp hx.symm⟩

private theorem map_chaconScaleBranch_translate (n r s : ℕ) (x : ChaconOdometer) :
    ((chaconOdometerMeasure.map (chaconScaleBranch n r)).map
      (fun y ↦ chaconScaleBranch n s x + y)) =
        chaconOdometerMeasure.map (chaconScaleBranch n (r+s)) := by
  have hmeas : Measurable (fun y ↦ chaconScaleBranch n s x + y) := measurable_const.add measurable_id
  rw [Measure.map_map hmeas (measurable_chaconScaleBranch n r)]
  have hx := chaconOdometer_translate_preserving x
  nth_rw 2 [← hx.map_eq]
  rw [Measure.map_map (measurable_chaconScaleBranch n _) hx.measurable]
  congr 1
  funext y
  simp only [Function.comp_apply, chaconScaleBranch, Nat.cast_add]
  ring

private theorem map_chaconScaleBranch_mod (n r : ℕ) :
    chaconOdometerMeasure.map (chaconScaleBranch n r) =
      chaconOdometerMeasure.map (chaconScaleBranch n (r % 3^n)) := by
  have hx := chaconOdometer_translate_preserving ((r/3^n : ℕ) : ChaconOdometer)
  nth_rw 2 [← hx.map_eq]
  rw [Measure.map_map (measurable_chaconScaleBranch n _) hx.measurable]
  congr 1
  funext y
  have hr : (r : ChaconOdometer) =
      3^n * ((r/3^n : ℕ) : ChaconOdometer) + ((r%3^n : ℕ) : ChaconOdometer) := by
    exact_mod_cast (Nat.div_add_mod r (3^n)).symm
  simp only [Function.comp_apply, chaconScaleBranch]
  rw [hr]
  ring

/-- The residue prefix is uniform and independent of its Haar-distributed tail. -/
theorem chaconOdometerMeasure_scaleBranch_decomposition (n : ℕ) :
    chaconOdometerMeasure = ((↑(3^n : ℕ) : ℝ≥0∞)⁻¹) •
      ∑ r : ZMod (3^n), chaconOdometerMeasure.map (chaconScaleBranch n r.val) := by
  let D r := chaconOdometerMeasure.map (chaconScaleBranch n r)
  let ν : Measure ChaconOdometer := ((↑(3^n : ℕ) : ℝ≥0∞)⁻¹) • ∑ r : ZMod (3^n), D r.val
  change _ = ν
  have hu (r : ℕ) : D r univ = 1 := by
    simp [D, Measure.map_apply (measurable_chaconScaleBranch n r) MeasurableSet.univ]
  have hν : IsProbabilityMeasure ν := by
    constructor
    rw [show ν univ = ((↑(3^n : ℕ) : ℝ≥0∞)⁻¹) * (∑ r : ZMod (3^n), D r.val) univ by rfl]
    simp only [Measure.finsetSum_apply, hu, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (by positivity) (by simp)
  have hInv : IsAddLeftInvariant ν := by
    constructor
    intro a
    obtain ⟨s, x, rfl⟩ := exists_chaconScaleBranch n a
    let t (y : ChaconOdometer) := chaconScaleBranch n s.val x + y
    have hmeas : Measurable t := measurable_const.add measurable_id
    have hmaps (r : ℕ) : (D r).map t = D (r+s.val) :=
      map_chaconScaleBranch_translate n r s.val x
    have hmod (r : ℕ) : D r = D (r % 3^n) := map_chaconScaleBranch_mod n r
    have hs : (∑ r : ZMod (3^n), D r.val).map t = ∑ r : ZMod (3^n), (D r.val).map t := by
      ext A hA
      simp only [Measure.map_apply hmeas hA, Measure.finsetSum_apply]
    change ν.map t = ν
    unfold ν
    rw [Measure.map_smul ((↑(3^n : ℕ) : ℝ≥0∞)⁻¹) hmeas.aemeasurable, hs]
    congr 1
    calc
      ∑ r : ZMod (3^n), (D r.val).map t = ∑ r : ZMod (3^n), D ((r+s).val) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [hmaps, ZMod.val_add]
        exact hmod _
      _ = ∑ r : ZMod (3^n), D r.val := Equiv.sum_comp (Equiv.addRight s) (fun r ↦ D r.val)
  let : IsAddHaarMeasure ν := isAddHaarMeasure_of_isCompact_nonempty_interior ν univ
    isCompact_univ (by simp) (by simp) (by simp)
  exact isAddHaarMeasure_eq_of_isProbabilityMeasure _ _

private theorem continuous_chaconScaleBranch (n r : ℕ) : Continuous (chaconScaleBranch n r) := by
  unfold chaconScaleBranch
  fun_prop

private theorem injective_chaconScaleBranch (n r : ℕ) :
    Function.Injective (chaconScaleBranch n r) := by
  intro x y h
  have he := add_right_cancel (show 3^n*x+(r : ChaconOdometer) = 3^n*y+r from h)
  exact mul_left_cancel₀ (pow_ne_zero n (by norm_num)) he

/-- The residue of an assembled odometer point is its prefixed digit block. -/
theorem chaconScaleBranch_residue (n : ℕ) (r : ZMod (3^n)) (x : ChaconOdometer) :
    PadicInt.toZModPow (p := 3) n (chaconScaleBranch n r.val x) = r := by
  have h₃ : PadicInt.toZModPow (p := 3) n ((3 : ChaconOdometer)^n) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton, Nat.cast_ofNat]
  simp only [chaconScaleBranch, map_add, map_mul, map_natCast, h₃, zero_mul, zero_add,
    ZMod.natCast_zmod_val]

/-- Discard the `n` least significant ternary digits. -/
noncomputable def chaconTail (n : ℕ) (x : ChaconOdometer) : ChaconOdometer :=
  Classical.choose (Classical.choose_spec (exists_chaconScaleBranch n x))

/-- Reassemble a point from its discarded prefix and remaining tail. -/
theorem chaconScaleBranch_tail (n : ℕ) (x : ChaconOdometer) :
    chaconScaleBranch n (PadicInt.toZModPow (p := 3) n x).val (chaconTail n x) = x := by
  let r := Classical.choose (exists_chaconScaleBranch n x)
  have he : chaconScaleBranch n r.val (chaconTail n x) = x :=
    Classical.choose_spec (Classical.choose_spec (exists_chaconScaleBranch n x))
  have hr := chaconScaleBranch_residue n r (chaconTail n x)
  rw [he] at hr
  rwa [hr]

theorem chaconTail_scaleBranch (n : ℕ) (r : ZMod (3^n)) (x : ChaconOdometer) :
    chaconTail n (chaconScaleBranch n r.val x) = x := by
  apply injective_chaconScaleBranch n r.val
  have h := chaconScaleBranch_tail n (chaconScaleBranch n r.val x)
  rwa [chaconScaleBranch_residue] at h

theorem measurable_chaconTail (n : ℕ) : Measurable (chaconTail n) := by
  intro A hA
  have he : chaconTail n ⁻¹' A = ⋃ r : ZMod (3^n), chaconScaleBranch n r.val '' A := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_image]
    constructor
    · exact fun hx ↦ ⟨PadicInt.toZModPow (p := 3) n x, chaconTail n x, hx,
        chaconScaleBranch_tail n x⟩
    · rintro ⟨r, y, hy, rfl⟩
      rwa [chaconTail_scaleBranch]
  rw [he]
  exact MeasurableSet.iUnion fun r ↦ ((continuous_chaconScaleBranch n r.val).isClosedEmbedding
    (injective_chaconScaleBranch n r.val)).measurableEmbedding.measurableSet_image' hA

/-- Integration conditional on the first `n` digits. -/
theorem integral_chaconScaleBranch_decomposition {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (n : ℕ) {f : ChaconOdometer → E}
    (hf : Integrable f chaconOdometerMeasure) :
    (∫ x, f x ∂chaconOdometerMeasure) = ((↑(3^n : ℕ) : ℝ)⁻¹) •
      ∑ r : ZMod (3^n), ∫ x, f (chaconScaleBranch n r.val x) ∂chaconOdometerMeasure := by
  let D (r : ZMod (3^n)) := chaconOdometerMeasure.map (chaconScaleBranch n r.val)
  have hμ : chaconOdometerMeasure = ((↑(3^n : ℕ) : ℝ≥0∞)⁻¹) • ∑ r, D r :=
    chaconOdometerMeasure_scaleBranch_decomposition n
  have hnn : ((↑(3^n : ℕ) : ℝ≥0∞)⁻¹) ≠ 0 := by simp
  have hfin : Integrable f (∑ r, D r) := by
    rwa [hμ, integrable_smul_measure hnn (ENNReal.inv_ne_top.mpr (by positivity))] at hf
  have hparts (r : ZMod (3^n)) : Integrable f (D r) := by
    refine hfin.mono_measure (Measure.le_iff.mpr fun A _ ↦ ?_)
    rw [Measure.finsetSum_apply]
    exact Finset.single_le_sum (f := fun j ↦ D j A) (fun _ _ ↦ zero_le) (Finset.mem_univ r)
  conv_lhs => rw [hμ]
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    integral_finsetSum_measure (fun r _ ↦ hparts r)]
  congr 1
  exact Finset.sum_congr rfl fun r _ ↦ integral_map
    (measurable_chaconScaleBranch n r.val).aemeasurable (hparts r).aestronglyMeasurable

/-- The finite prefix, regarded as an ordinary natural number in the odometer. -/
noncomputable def chaconPrefix (n : ℕ) (x : ChaconOdometer) : ChaconOdometer :=
  ((PadicInt.toZModPow (p := 3) n x).val : ChaconOdometer)

theorem measurable_chaconPrefix (n : ℕ) : Measurable (chaconPrefix n) := by
  intro A _
  have he : chaconPrefix n ⁻¹' A =
      ⋃ r : {r : ZMod (3^n) // (r.val : ChaconOdometer) ∈ A},
        Set.range (chaconScaleBranch n r.val.val) := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_range]
    constructor
    · exact fun hx ↦ ⟨⟨PadicInt.toZModPow (p := 3) n x, hx⟩, chaconTail n x,
        chaconScaleBranch_tail n x⟩
    · rintro ⟨r, y, rfl⟩
      simpa only [chaconPrefix, chaconScaleBranch_residue] using r.property
  rw [he]
  exact MeasurableSet.iUnion fun r ↦
    (isCompact_range (continuous_chaconScaleBranch n r.val.val)).isClosed.measurableSet

theorem dist_chaconPrefix_le (n : ℕ) (x : ChaconOdometer) :
    dist x (chaconPrefix n x) ≤ ((3 : ℝ)⁻¹)^n := by
  have h : x = (3 : ChaconOdometer)^n*chaconTail n x + chaconPrefix n x :=
    (chaconScaleBranch_tail n x).symm
  rw [dist_eq_norm, show x - chaconPrefix n x = (3 : ChaconOdometer)^n*chaconTail n x by
    exact (sub_eq_iff_eq_add).2 h]
  calc
    ‖(3 : ChaconOdometer)^n*chaconTail n x‖ ≤ ‖(3 : ChaconOdometer)^n‖ * ‖chaconTail n x‖ :=
      norm_mul_le _ _
    _ ≤ ‖(3 : ChaconOdometer)^n‖ * 1 :=
      mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (norm_nonneg _)
    _ = ((3 : ℝ)⁻¹)^n := by
      rw [mul_one, norm_pow, show ‖(3 : ChaconOdometer)‖ = (3 : ℝ)⁻¹ by
        simpa only [Nat.cast_ofNat] using (PadicInt.norm_p (p := 3))]

/-- Every integrable function of the prefix is exactly independent of the remaining tail. -/
theorem integral_chaconPrefix_tail_preimage {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (n : ℕ) (A : Set ChaconOdometer)
    (hA : MeasurableSet A) (f : ChaconOdometer → E)
    (hf : Integrable (f ∘ chaconPrefix n) chaconOdometerMeasure) :
    (∫ x in chaconTail n ⁻¹' A, f (chaconPrefix n x) ∂chaconOdometerMeasure) =
      chaconOdometerMeasure.real A •
        ∫ x, f (chaconPrefix n x) ∂chaconOdometerMeasure := by
  let S := chaconTail n ⁻¹' A
  have hS : MeasurableSet S := measurable_chaconTail n hA
  change (∫ x in S, (f ∘ chaconPrefix n) x ∂chaconOdometerMeasure) =
    chaconOdometerMeasure.real A • ∫ x, (f ∘ chaconPrefix n) x ∂chaconOdometerMeasure
  rw [← integral_indicator hS, integral_chaconScaleBranch_decomposition n (hf.indicator hS),
    integral_chaconScaleBranch_decomposition n hf]
  have he (r : ZMod (3^n)) (x : ChaconOdometer) :
      S.indicator (f ∘ chaconPrefix n) (chaconScaleBranch n r.val x) =
      A.indicator (fun _ ↦ f (r.val : ChaconOdometer)) x := by
    simp only [Set.indicator, S, mem_preimage, chaconTail_scaleBranch, Function.comp_apply,
      chaconPrefix, chaconScaleBranch_residue]
  simp only [he, integral_indicator_const _ hA, Function.comp_apply, chaconPrefix,
    chaconScaleBranch_residue, integral_const, probReal_univ, one_smul, ← Finset.smul_sum,
    smul_comm ((↑(3^n : ℕ) : ℝ)⁻¹) (chaconOdometerMeasure.real A)]

/-- A fixed measurable event of the distant tail becomes independent of every
integrable test on the odometer. -/
theorem tendsto_integral_chaconTail_preimage {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (A : Set ChaconOdometer)
    (hA : MeasurableSet A) {f : ChaconOdometer → E}
    (hf : Integrable f chaconOdometerMeasure) :
    Tendsto (fun n : ℕ ↦ ∫ x in chaconTail n ⁻¹' A, f x ∂chaconOdometerMeasure) atTop
      (𝓝 (chaconOdometerMeasure.real A • ∫ x, f x ∂chaconOdometerMeasure)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g, hfg, hg⟩ := hf.exists_boundedContinuous_integral_sub_le (by linarith : 0 < ε/8)
  obtain ⟨δ, hδ, hU⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous g.continuous) (ε/8) (by linarith)
  have hp : Tendsto (fun n : ℕ ↦ ((3 : ℝ)⁻¹)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  filter_upwards [(tendsto_order.mp hp).2 δ hδ] with n hn
  let G := g ∘ chaconPrefix n
  have hG : Integrable G chaconOdometerMeasure :=
    Integrable.of_bound (g.continuous.measurable.comp (measurable_chaconPrefix n)).aestronglyMeasurable
      ‖g‖ (ae_of_all _ fun x ↦ g.norm_coe_le_norm (chaconPrefix n x))
  have hd (x : ChaconOdometer) : ‖g x - G x‖ ≤ ε/8 := by
    have hd' := hU (dist_chaconPrefix_le n x |>.trans_lt hn)
    simpa only [dist_eq_norm, G, Function.comp_apply] using hd'.le
  have hcost : (∫ x, ‖f x - G x‖ ∂chaconOdometerMeasure) ≤ ε/4 := by
    calc
      (∫ x, ‖f x - G x‖ ∂chaconOdometerMeasure) ≤
          ∫ x, ‖f x - g x‖ + ε/8 ∂chaconOdometerMeasure := by
        apply integral_mono (hf.sub hG).norm ((hf.sub hg).norm.add (integrable_const _))
        intro x
        have ht := dist_triangle (f x) (g x) (G x)
        simp only [dist_eq_norm] at ht
        exact ht.trans (add_le_add_right (hd x) _)
      _ ≤ ε/4 := by
        change (∫ x, ‖(f - ⇑g) x‖ + ε/8 ∂chaconOdometerMeasure) ≤ ε/4
        rw [integral_add (hf.sub hg).norm (integrable_const _), integral_const,
          probReal_univ, one_smul]
        have hfg' : (∫ x, ‖(f - ⇑g) x‖ ∂chaconOdometerMeasure) ≤ ε/8 := hfg
        linarith only [hfg']
  let S := chaconTail n ⁻¹' A
  have hind : (∫ x in S, G x ∂chaconOdometerMeasure) =
      chaconOdometerMeasure.real A • ∫ x, G x ∂chaconOdometerMeasure :=
    integral_chaconPrefix_tail_preimage n A hA _ hG
  have hsave : ‖∫ x in S, (f-G) x ∂chaconOdometerMeasure‖ ≤ ε/4 :=
    (norm_integral_le_integral_norm _).trans
      ((integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun _ ↦ norm_nonneg _)
        (hf.sub hG).norm).trans hcost)
  have hbase : ‖∫ x, (f-G) x ∂chaconOdometerMeasure‖ ≤ ε/4 :=
    (norm_integral_le_integral_norm _).trans hcost
  have hc0 : 0 ≤ chaconOdometerMeasure.real A := ENNReal.toReal_nonneg
  have hc1 : chaconOdometerMeasure.real A ≤ 1 := measureReal_le_one
  have hcostBase : ‖chaconOdometerMeasure.real A • ∫ x, (f-G) x ∂chaconOdometerMeasure‖ ≤ ε/4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc1).trans hbase
  rw [dist_eq_norm]
  change ‖(∫ x in S, f x ∂chaconOdometerMeasure) -
    chaconOdometerMeasure.real A • (∫ x, f x ∂chaconOdometerMeasure)‖ < ε
  have he : (∫ x in S, f x ∂chaconOdometerMeasure) -
      chaconOdometerMeasure.real A • (∫ x, f x ∂chaconOdometerMeasure) =
      (∫ x in S, (f-G) x ∂chaconOdometerMeasure) -
        chaconOdometerMeasure.real A • (∫ x, (f-G) x ∂chaconOdometerMeasure) := by
    change _ = (∫ x in S, f x - G x ∂chaconOdometerMeasure) -
      chaconOdometerMeasure.real A • (∫ x, f x - G x ∂chaconOdometerMeasure)
    rw [integral_sub hf hG, integral_sub hf.integrableOn hG.integrableOn, smul_sub, ← hind]
    abel
  rw [he]
  exact (norm_sub_le _ _).trans_lt (by linarith)

end Mixing
end

/-! ## Mixing.ChaconTowerPolynomialLimits -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/




/-! # Polynomial limits along the multiples of Chacon's tower heights -/

section

open MeasureTheory Filter Set
open scoped Classical ENNReal Topology

namespace Mixing

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Translations by a fixed multiple of `3^n` converge strongly on odometer L¹. -/
theorem tendsto_integral_norm_chaconTranslate (m : ℕ)
    {F : ChaconOdometer → ℂ} (hF : Integrable F chaconOdometerMeasure) :
    Tendsto (fun n : ℕ ↦ ∫ x, ‖F (x + 3^n*m) - F x‖ ∂chaconOdometerMeasure) atTop (𝓝 0) := by
  let v := (memLp_one_iff_integrable.mpr hF).toLp F
  let a (n : ℕ) : ChaconOdometer := 3^n*m
  let v' (n : ℕ) := Lp.compMeasurePreserving (fun x ↦ x + a n)
    (chaconOdometer_translate_preserving (a n)) v
  have hshift : Tendsto a atTop (𝓝 0) := by
    simpa [a] using tendsto_chaconOdometer_pow_three.mul_const (m : ChaconOdometer)
  have hlim : Tendsto v' atTop (𝓝 v) :=
    (tendsto_chaconOdometer_translate_Lp_general (p := 1) (by simp) v).comp hshift
  have hv := (memLp_one_iff_integrable.mpr hF).coeFn_toLp
  have he (n : ℕ) : (∫ x, ‖F (x + a n) - F x‖ ∂chaconOdometerMeasure) = ‖v' n - v‖ := by
    change (∫ x, ‖((F ∘ fun y ↦ y + a n) - F) x‖ ∂chaconOdometerMeasure) = _
    rw [L1.norm_sub_eq_lintegral,
      integral_norm_eq_lintegral_enorm
        ((((chaconOdometer_translate_preserving (a n)).integrable_comp_of_integrable hF).sub hF).aestronglyMeasurable)]
    congr 1
    apply lintegral_congr_ae
    filter_upwards [Lp.coeFn_compMeasurePreserving v (chaconOdometer_translate_preserving (a n)),
      (chaconOdometer_translate_preserving (a n)).quasiMeasurePreserving.ae_eq_comp hv, hv] with x h₁ h₂ h₃
    change ‖F (x + a n) - F x‖ₑ = ‖v' n x - v x‖ₑ
    rw [h₁, h₃]
    congr 2
    exact h₂.symm
  have hn : Tendsto (fun n ↦ ‖v' n - v‖) atTop (𝓝 0) := by simpa using (hlim.sub_const v).norm
  exact hn.congr fun n ↦ (he n).symm

private theorem tendsto_chaconWeightedTailTranslate (m : ℕ)
    {A : Set ChaconOdometer} (hA : MeasurableSet A)
    {F g : ChaconOdometer → ℂ} (hF : Integrable F chaconOdometerMeasure)
    (hgm : Measurable g) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hgb : ∀ x, ‖g x‖ ≤ C₀) :
    Tendsto (fun n : ℕ ↦ ∫ x in chaconTail n ⁻¹' A, g x * F (x + 3^n*m) ∂chaconOdometerMeasure)
      atTop (𝓝 (chaconOdometerMeasure.real A • ∫ x, g x * F x ∂chaconOdometerMeasure)) := by
  let I (n : ℕ) := ∫ x in chaconTail n ⁻¹' A, g x * F (x + 3^n*m) ∂chaconOdometerMeasure
  let J (n : ℕ) := ∫ x in chaconTail n ⁻¹' A, g x * F x ∂chaconOdometerMeasure
  have hgF (G : ChaconOdometer → ℂ) (hG : Integrable G chaconOdometerMeasure) :
      Integrable (fun x ↦ g x * G x) chaconOdometerMeasure := by
    refine (hG.norm.const_mul C₀).mono' (hgm.aestronglyMeasurable.mul hG.aestronglyMeasurable) ?_
    exact ae_of_all _ fun x ↦ (norm_mul ..).le.trans (mul_le_mul_of_nonneg_right (hgb x) (norm_nonneg _))
  have hJ := tendsto_integral_chaconTail_preimage A hA (hgF F hF)
  have hnorm (n : ℕ) : ‖I n - J n‖ ≤
      C₀ * ∫ x, ‖F (x + 3^n*m) - F x‖ ∂chaconOdometerMeasure := by
    let S := chaconTail n ⁻¹' A
    let G (x : ChaconOdometer) := F (x + 3^n*m)
    have hG : Integrable G chaconOdometerMeasure :=
      (chaconOdometer_translate_preserving (3^n*m)).integrable_comp_of_integrable hF
    change ‖(∫ x in S, g x * G x ∂chaconOdometerMeasure) -
      (∫ x in S, g x * F x ∂chaconOdometerMeasure)‖ ≤ _
    rw [← integral_sub (hgF G hG).integrableOn (hgF F hF).integrableOn]
    calc
      _ ≤ ∫ x in S, ‖g x * G x - g x * F x‖ ∂chaconOdometerMeasure :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ x in S, C₀ * ‖G x - F x‖ ∂chaconOdometerMeasure := by
        have h₀ : Integrable (fun x ↦ ‖g x * G x - g x * F x‖) chaconOdometerMeasure :=
          ((hgF G hG).sub (hgF F hF)).norm
        have h₁ : Integrable (fun x ↦ C₀ * ‖G x - F x‖) chaconOdometerMeasure :=
          (hG.sub hF).norm.const_mul C₀
        refine integral_mono h₀.integrableOn h₁.integrableOn (fun x ↦ ?_)
        rw [← mul_sub, norm_mul]
        exact mul_le_mul_of_nonneg_right (hgb x) (norm_nonneg _)
      _ ≤ ∫ x, C₀ * ‖G x - F x‖ ∂chaconOdometerMeasure :=
        integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun _ ↦ mul_nonneg hC₀ (norm_nonneg _))
          ((hG.sub hF).norm.const_mul C₀)
      _ = _ := integral_const_mul _ _
  have hz : Tendsto (fun n ↦ I n - J n) atTop (𝓝 0) := by
    apply squeeze_zero_norm hnorm
    simpa using (tendsto_integral_norm_chaconTranslate m hF).const_mul C₀
  have he (n : ℕ) : I n - J n + J n = I n := sub_add_cancel _ _
  simpa only [zero_add] using (hz.add hJ).congr he

/-- The tower action formula using the high-digit tail directly, including
after a fixed additional tower offset. -/
theorem chaconTower_act_tail (n m : ℕ) (x : ChaconOdometer) (j : ℤ) :
    chaconTowerSystem.act (Multiplicative.ofAdd (↑(m*chaconTowerHeight n) : ℤ))
        (chaconTowerSystem.act (Multiplicative.ofAdd j) (x, false)) =
      chaconTowerSystem.act (Multiplicative.ofAdd (-(chaconSpacerCount m (chaconTail n x) : ℤ)))
        (chaconTowerSystem.act (Multiplicative.ofAdd j) (x + 3^n*m, false)) := by
  let r := PadicInt.toZModPow (p := 3) n x
  have hx := chaconScaleBranch_tail n x
  have he := chaconTower_action_at_height n m r.val (ZMod.val_lt r) (chaconTail n x)
  change (3 : ChaconOdometer)^n * chaconTail n x + (r.val : ChaconOdometer) = x at hx
  have hshift : (3 : ChaconOdometer)^n*(chaconTail n x + m) + (r.val : ChaconOdometer) =
      x + 3^n*m := calc
    _ = ((3 : ChaconOdometer)^n*chaconTail n x + (r.val : ChaconOdometer)) + 3^n*m := by ring
    _ = _ := by rw [hx]
  have hcomm (a b : ℤ) (w : ChaconOdometer × Bool) :
      chaconTowerSystem.act (Multiplicative.ofAdd a) (chaconTowerSystem.act (Multiplicative.ofAdd b) w) =
      chaconTowerSystem.act (Multiplicative.ofAdd b) (chaconTowerSystem.act (Multiplicative.ofAdd a) w) := by
    rw [← Function.comp_apply (f := chaconTowerSystem.act (Multiplicative.ofAdd a)),
      ← chaconTowerSystem.act_mul, mul_comm, chaconTowerSystem.act_mul]
    rfl
  rw [hx, hshift] at he
  rw [hcomm _ j, hcomm _ j, he]

/-- The coefficients of the height-multiple limit, as spacer probabilities. -/
noncomputable def chaconSpacerProbability (m k : ℕ) : ℝ :=
  chaconOdometerMeasure.real {x | chaconSpacerCount m x = k}

private theorem tendsto_chaconTowerOffset (m : ℕ) (j : ℤ)
    {f : ChaconOdometer × Bool → ℂ} {g : ChaconOdometer → ℂ}
    (hf : Measurable f) (hg : Measurable g)
    {C D : ℝ} (hD : 0 ≤ D)
    (hfb : ∀ x, ‖f x‖ ≤ C) (hgb : ∀ x, ‖g x‖ ≤ D) :
    Tendsto (fun n : ℕ ↦ ∫ x, g x *
      f (chaconTowerSystem.act (Multiplicative.ofAdd (↑(m*chaconTowerHeight n) : ℤ))
        (chaconTowerSystem.act (Multiplicative.ofAdd j) (x, false))) ∂chaconOdometerMeasure) atTop
      (𝓝 (∑ k ∈ Finset.range (m+1), chaconSpacerProbability m k •
        ∫ x, g x * f (chaconTowerSystem.act (Multiplicative.ofAdd (-(k : ℤ)))
          (chaconTowerSystem.act (Multiplicative.ofAdd j) (x, false))) ∂chaconOdometerMeasure)) := by
  let A (k : ℕ) : Set ChaconOdometer := {x | chaconSpacerCount m x = k}
  let F (k : ℕ) (x : ChaconOdometer) :=
    f (chaconTowerSystem.act (Multiplicative.ofAdd (-(k : ℤ)))
      (chaconTowerSystem.act (Multiplicative.ofAdd j) (x, false)))
  have hA (k : ℕ) : MeasurableSet (A k) :=
    measurable_chaconSpacerCount m (measurableSet_singleton _)
  have hF (k : ℕ) : Measurable (F k) :=
    hf.comp ((chaconTowerSystem.preserves _).measurable.comp
      ((chaconTowerSystem.preserves _).measurable.comp (measurable_id.prodMk measurable_const)))
  have hFi (k : ℕ) : Integrable (F k) chaconOdometerMeasure :=
    Integrable.of_bound (hF k).aestronglyMeasurable C (ae_of_all _ fun _ ↦ hfb _)
  have hlim (k : ℕ) := tendsto_chaconWeightedTailTranslate m (hA k) (hFi k) hg hD hgb
  refine (tendsto_finsetSum _ fun k _ ↦ hlim k).congr fun n ↦ ?_
  rw [← Finset.sum_congr rfl (fun k _ ↦ integral_indicator (measurable_chaconTail n (hA k)))]
  rw [← integral_finsetSum]
  · apply integral_congr_ae
    refine ae_of_all _ fun x ↦ ?_
    have h := chaconSpacerCount_le m (chaconTail n x)
    simp only [Set.indicator, mem_preimage, A, mem_ofPred_eq, Finset.sum_ite_eq,
      Finset.mem_range.mpr (Nat.lt_succ_iff.mpr h), ite_true, F, chaconTower_act_tail]
  · intro k _
    apply Integrable.indicator _ (measurable_chaconTail n (hA k))
    have hm : Measurable (fun x : ChaconOdometer ↦ F k (x + 3^n*m)) :=
      (hF k).comp (measurable_id.add measurable_const)
    exact Integrable.of_bound (hg.mul hm).aestronglyMeasurable (D*C) (ae_of_all _ fun x ↦
      (norm_mul _ _).le.trans (mul_le_mul (hgb x) (hfb _) (norm_nonneg _) hD))

/-- Integrating on the tower amounts to integrating on its bottom and its
occupied top, then applying the common normalization. -/
theorem integral_chaconTower_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {H : ChaconOdometer × Bool → E}
    (hH : Measurable H) {C : ℝ} (hC : ∀ x, ‖H x‖ ≤ C) :
    (∫ x, H x ∂chaconTowerSystem.measure) =
      ((1 + chaconOdometerMeasure chaconSpacer)⁻¹).toReal •
        ((∫ x, H (x, false) ∂chaconOdometerMeasure) +
          ∫ x in chaconSpacer, H (x, true) ∂chaconOdometerMeasure) := by
  let μ := chaconOdometerMeasure
  let b : ChaconOdometer → ChaconOdometer × Bool := towerBottom
  let t : ChaconOdometer → ChaconOdometer × Bool := towerTop
  have hb : Measurable b := measurable_id.prodMk measurable_const
  have ht : Measurable t := measurable_id.prodMk measurable_const
  have hbi : Integrable H (μ.map b) := Integrable.of_bound hH.aestronglyMeasurable _ (ae_of_all _ hC)
  have hti : Integrable H ((μ.restrict chaconSpacer).map t) :=
    Integrable.of_bound hH.aestronglyMeasurable _ (ae_of_all _ hC)
  change (∫ x, H x ∂((1 + μ chaconSpacer)⁻¹ • (μ.map b + (μ.restrict chaconSpacer).map t))) = _
  rw [integral_smul_measure, integral_add_measure hbi hti,
    integral_map hb.aemeasurable hbi.aestronglyMeasurable, integral_map ht.aemeasurable hti.aestronglyMeasurable]
  rfl

/-- The correlation version of the polynomial weak limit along `m*h_n`, for
all bounded measurable complex observables, with the sign convention of the
paper's Koopman action. -/
theorem tendsto_chaconTower_polynomial_correlations (m : ℕ)
    {f g : ChaconOdometer × Bool → ℂ} (hf : Measurable f) (hg : Measurable g)
    {C D : ℝ} (hD : 0 ≤ D)
    (hfb : ∀ x, ‖f x‖ ≤ C) (hgb : ∀ x, ‖g x‖ ≤ D) :
    Tendsto (fun n : ℕ ↦ ∫ x, g x *
      f (chaconTowerSystem.act (Multiplicative.ofAdd (↑(m*chaconTowerHeight n) : ℤ)) x)
          ∂chaconTowerSystem.measure) atTop
      (𝓝 (∑ k ∈ Finset.range (m+1), chaconSpacerProbability m k •
        ∫ x, g x * f (chaconTowerSystem.act (Multiplicative.ofAdd (-(k : ℤ))) x)
          ∂chaconTowerSystem.measure)) := by
  let μ := chaconOdometerMeasure
  let c := ((1 + μ chaconSpacer)⁻¹).toReal
  let b (x : ChaconOdometer) := g (x, false)
  let t := chaconSpacer.indicator (fun x : ChaconOdometer ↦ g (x, true))
  let I (k : ℤ) := ∫ x, g x * f (chaconTowerSystem.act (Multiplicative.ofAdd k) x)
    ∂chaconTowerSystem.measure
  let J (j : ℤ) (q : ChaconOdometer → ℂ) (k : ℤ) :=
    ∫ x, q x * f (chaconTowerSystem.act (Multiplicative.ofAdd k)
      (chaconTowerSystem.act (Multiplicative.ofAdd j) (x, false))) ∂μ
  have hb : Measurable b := hg.comp (measurable_id.prodMk measurable_const)
  have ht : Measurable t := (hg.comp (measurable_id.prodMk measurable_const)).indicator chaconSpacer_measurable
  have htNorm (x : ChaconOdometer) : ‖t x‖ ≤ D := by
    by_cases h : x ∈ chaconSpacer
    · simpa only [t, indicator_of_mem h] using hgb (x, true)
    · simpa only [t, indicator_of_notMem h, norm_zero] using hD
  have hbot := tendsto_chaconTowerOffset m 0 hf hb hD hfb (fun x ↦ hgb (x, false))
  have htop := tendsto_chaconTowerOffset m 1 hf ht hD hfb htNorm
  have hI (k : ℤ) : I k = c • (J 0 b k + J 1 t k) := by
    have hp : Measurable (fun x ↦ g x * f (chaconTowerSystem.act (Multiplicative.ofAdd k) x)) :=
      hg.mul (hf.comp (chaconTowerSystem.preserves _).measurable)
    change _ = _
    rw [show I k = (∫ x, g x * f (chaconTowerSystem.act (Multiplicative.ofAdd k) x)
      ∂chaconTowerSystem.measure) from rfl, integral_chaconTower_split hp (C := D*C) (fun x ↦
      (norm_mul _ _).le.trans (mul_le_mul (hgb x) (hfb _) (norm_nonneg _) hD))]
    congr 1
    have hB : J 0 b k = ∫ x, b x * f (chaconTowerSystem.act (Multiplicative.ofAdd k) (x, false)) ∂μ := by
      unfold J
      rw [show Multiplicative.ofAdd (0 : ℤ) = 1 by rfl, chaconTowerSystem.act_one]
      rfl
    rw [hB]
    congr 1
    unfold J
    rw [← integral_indicator chaconSpacer_measurable]
    apply integral_congr_ae
    refine ae_of_all _ fun x ↦ ?_
    by_cases h : x ∈ chaconSpacer
    · simp only [indicator_of_mem h, t, chaconTower_bottom_step, h, ite_true]
    · simp only [indicator_of_notMem h, t, zero_mul]
  have hfilt : Tendsto (fun n : ℕ ↦ c • (J 0 b (m*chaconTowerHeight n) +
      J 1 t (m*chaconTowerHeight n))) atTop
      (𝓝 (c • ((∑ k ∈ Finset.range (m+1), chaconSpacerProbability m k • J 0 b (-(k : ℤ))) +
        (∑ k ∈ Finset.range (m+1), chaconSpacerProbability m k • J 1 t (-(k : ℤ)))))) :=
    tendsto_const_nhds.smul (hbot.add htop)
  change Tendsto (fun n : ℕ ↦ I (m * chaconTowerHeight n)) atTop
      (𝓝 (∑ k ∈ Finset.range (m+1), chaconSpacerProbability m k • I (-(k : ℤ))))
  simp only [hI, smul_comm (α := ℂ) _ c, smul_add, Finset.sum_add_distrib, ← Finset.smul_sum]
  simpa only [smul_add] using hfilt

end Mixing
end
