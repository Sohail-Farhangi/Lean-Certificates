module
public import Katznelson.MatchHaar

/-! A coupling bound on arbitrary neighborhoods of rotated samples. Only the original ball probabilities enter the proof. -/
@[expose] public section
noncomputable section
namespace Katznelson.Pairing
open Finset MeasureTheory Spacer
open scoped ENNReal Quaternion

variable {m : ℕ} {f : Fin m → Spin} {δ α : ℝ}

theorem volume (hf : Coupled law f δ α) (u v : Spin)
    (I : Finset (Fin m)) {s : Set Spin} (hs : MeasurableSet s)
    (h : ∀ i ∈ I, ∀ x : Spin, dist (twist u v (f i)) x < δ → x ∈ s) :
    I.card/(m:ℝ) ≤ law.real s + α := by
  obtain ⟨K,hK,hc,hμ,he⟩ := hf
  let T := (twist u v) ⁻¹' s
  let bad (i : Fin m) := {x | δ ≤ dist (f i) x}
  have ha (i : Fin m) (hi : i ∈ I) :
      1/(m:ℝ) ≤ (K i).real T + (K i).real (bad i) := by
    rw [← hc i]
    refine (measureReal_mono ?_).trans (measureReal_union_le T (bad i))
    intro x _
    by_cases hx : δ ≤ dist (f i) x
    · exact Or.inr hx
    exact Or.inl (h i hi _ (by rw [iso];exact not_le.mp hx))
  have hb := sum_le_sum ha
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one] at hb
  have hu : ∑ i, (K i).real T = law.real s := by
    have ht : law T = law s := (preserve u v).measure_preimage hs.nullMeasurableSet
    unfold Measure.real
    rw [← ht,← hμ,Measure.finsetSum_apply,ENNReal.toReal_sum (by intros; finiteness)]
  apply hb.trans
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_).trans ?_
  · intros; positivity
  rw [sum_add_distrib,hu]
  exact add_le_add le_rfl he.le

end Katznelson.Pairing
end
