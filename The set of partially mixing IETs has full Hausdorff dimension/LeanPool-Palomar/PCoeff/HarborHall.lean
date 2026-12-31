module

public import PCoeff.HarborOwing

/-! # Integrated first-return inequality -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}


namespace Harbor
open Traverse Traverse.Region
variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {M : List (Arrow (Fin k))}
  {y v : Fin k → ℝ} {N : ℕ}

open Prism.Hinge.Strand
variable {A G B : Set ℝ}

open Relay
open scoped Classical
variable {F H : Set ℝ}


theorem sweep_meas (ht : Measurable T) (ha : MeasurableSet A) (hf : MeasurableSet F) (n : ℕ) :
    MeasurableSet (sweep T A F n) :=
  (Finset.range n).measurableSet_biUnion fun j _ ↦
    (hf.preimage (ht.iterate j)).inter ha

theorem hall_measure (ht : MeasurePreserving T (volume.restrict A) (volume.restrict A))
    (ha : MeasurableSet A) (ha' : volume A ≠ ∞) (hf : MeasurableSet F) (hf' : F ⊆ A)
    (hg : MeasurableSet G) (hg' : G ⊆ F) (hh : MeasurableSet H) (hh' : H ⊆ A)
    (hs : sends T F G H n) :
    n * volume.real G ≤ n * volume.real H + volume.real (sweep T A F n) := by
  let μ := volume.restrict A
  let E := sweep T A F n
  have he := sweep_meas ht.measurable ha hf n
  have : IsFiniteMeasure μ := ⟨by rw [show μ = volume.restrict A from rfl,
    Measure.restrict_apply_univ]; exact ha'.lt_top⟩
  have hv (D : Set ℝ) (hd : MeasurableSet D) (hs : D ⊆ A) : volume.real D = μ.real D :=
    by simp only [μ,Measure.real,Measure.restrict_apply hd,inter_eq_left.mpr hs]
  rw [hv G hg (hg'.trans hf'),hv H hh hh',hv E he (sweep_sub ..)]
  obtain ⟨h₁,h₂⟩ := Relay.visits ht hg 0 n
  obtain ⟨h₃,h₄⟩ := Relay.visits ht hh 0 n

  have hi : Integrable (E.indicator (fun _ ↦ (1:ℝ))) μ :=
    (integrable_const _).indicator he
  have h₅ : (∫ a, E.indicator (fun _ ↦ (1:ℝ)) a ∂volume.restrict A) =
      μ.real (sweep T A F n) := integral_indicator_one he
  rw [← h₂,← h₄,← h₅,← integral_add h₃ hi]
  apply integral_mono_ae h₁ (h₃.add hi)
  filter_upwards [ae_restrict_mem ha] with a h
  simp only [Pi.add_apply,Function.iterate_zero_apply]
  refine (count_le hg' hs le_rfl a).trans (add_le_add le_rfl ?_)
  split
  next ho =>
      obtain ⟨i,hj,h₀,_⟩ := ho
      rw [Set.indicator_of_mem (show a ∈ E from
        mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr hj,hg' h₀,h⟩)]
  exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _

end Harbor
end RankBand
end PMix.Fixed
