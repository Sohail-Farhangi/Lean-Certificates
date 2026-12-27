module
public import Szemeredi.SmallPrediction
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Recovery of the origin in the trace argument

A separately exchangeable binary array that admits finite approximations
using arbitrarily few bits per site, at arbitrarily small error per site,
is determined at the origin by its punctured array. The estimate uses
weighted majority in place of the entropy chain rule.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace
open scoped ENNReal

namespace Szemeredi.Seeds

variable {Ω J : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (X : J → Ω → Bool) (o : J)

/-- A list of distinct sites admits a code at vanishing rate and distortion.
The encoder can see the whole underlying space, including auxiliary seeds. -/
def Compressible : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (N L : ℕ) (s : ℕ → J) (E : Fin (2 ^ L) → ℕ → Bool)
    (c : Ω → Fin (2 ^ L)),
    InjOn s (Iio N) ∧ (L : ℝ) < ε * N ∧
    (∀ j < N, Measurable (fun x => E (c x) j)) ∧
    ∀ j < N, μ.real {x | E (c x) j ≠ X (s j) x} ≤ ε

/-- Exchange transformations move any chosen site to the origin. -/
def TransitiveSites : Prop :=
  ∀ i, ∃ (e : J ≃ J) (T : Ω → Ω),
    e i = o ∧ MeasurePreserving T μ μ ∧ ∀ j x, X j (T x) = X (e j) x

abbrev punctured : MeasurableSpace Ω :=
  ⨆ j, ⨆ (_ : j ≠ o), MeasurableSpace.comap (X j) inferInstance

omit [MeasurableSpace Ω] in
theorem measurable_punctured {j : J} (hj : j ≠ o) :
    Measurable[punctured X o] (X j) :=
  measurable_iff_comap_le.mpr (le_iSup₂_of_le j hj le_rfl)

theorem approximate_origin (hX : ∀ i, Measurable (X i))
    (hT : TransitiveSites μ X o) (hC : Compressible μ X) (δ : ℝ) (hδ : 0 < δ) :
    ∃ g : Ω → Bool, Measurable[punctured X o] g ∧ μ.real {x | g x ≠ X o x} < δ := by
  obtain ⟨N, L, s, E, c, hs, hL, hc, herr⟩ := hC (δ / 8) (by positivity)
  let Y := fun x j => X (s j) x
  obtain ⟨j, hj, hb⟩ := small_prediction (X := Y) E μ N L (by simp)
    (fun l _ => hX (s l)) c hc hL herr
  obtain ⟨e, T, he, hm, h⟩ := hT (s j)
  refine ⟨fun x => forecast E (Y (T x)) j, ?_, ?_⟩
  · refine @measurable_forecast Ω _ (punctured X o) _ E (fun x => Y (T x)) j ?_
    intro l hl
    have hn : e (s l) ≠ o := by
      rw [← he]
      exact e.injective.ne (fun hh => hl.ne (hs (hl.trans hj) hj hh))
    simpa only [Y, h] using measurable_punctured X o hn
  · let D := {x | forecast E (Y x) j ≠ Y x j}
    have hD : MeasurableSet D :=
      measurable_mismatch (measurable_forecast (X := Y) E j (fun l _ => hX (s l))) (hX (s j))
    have eq : {x | forecast E (Y (T x)) j ≠ X o x} = T ⁻¹' D := by
      ext x
      simp only [D, Y, mem_preimage, mem_ofPred_eq, h, he]
    rw [eq, hm.measureReal_preimage hD.nullMeasurableSet]
    exact hb.trans_eq (by ring)

/-- Every binary quantization of the origin label can be reconstructed
from the other quantized labels, up to a null set. -/
theorem recover_origin (hX : ∀ i, Measurable (X i)) (hT : TransitiveSites μ X o)
    (hC : Compressible μ X) :
    ∃ A, MeasurableSet[punctured X o] A ∧ ∀ᵐ x ∂μ, x ∈ A ↔ X o x = true := by
  let r := fun n : ℕ => (1/2 : ℝ)^n
  choose g hg herr using fun n : ℕ => approximate_origin μ X o hX hT hC (r n) (by
    unfold r; positivity)
  let D := fun n => {x | g n x ≠ X o x}
  have hs : (∑' n, μ (D n)) ≠ ∞ := by
    have hr : Summable r := summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum (g := fun n => ENNReal.ofReal (r n))
      (fun n => ?_)) ?_)
    · rw [← ENNReal.ofReal_toReal (measure_ne_top μ (D n))]
      exact ENNReal.ofReal_le_ofReal (herr n).le
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by unfold r; positivity) hr]
      exact ENNReal.ofReal_lt_top
  let B := fun n => {x | g n x = true}
  have hB : ∀ n, MeasurableSet[punctured X o] (B n) :=
    fun n => (hg n) (measurableSet_singleton true)
  refine ⟨⋃ n, ⋂ m ≥ n, B m, MeasurableSet.iUnion fun n =>
    MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => hB m, ?_⟩
  filter_upwards [ae_eventually_notMem hs] with x hx
  simp only [mem_iUnion, mem_iInter, ← eventually_atTop]
  have he : ∀ᶠ n in atTop, g n x = X o x := by
    simpa only [D, mem_ofPred_eq, not_not] using hx
  exact ⟨fun h => (he.and h).exists.elim fun n hn => hn.1.symm.trans hn.2,
    fun h => he.mono fun _ hn => hn.trans h⟩

end Szemeredi.Seeds
