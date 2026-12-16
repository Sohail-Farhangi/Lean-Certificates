module
public import Katznelson.CutAverage

/-! Open-event visit counts: the upper bound passes to the limit by lower semicontinuity, even for a full-profile mismatch. -/
@[expose] public section
noncomputable section
namespace Katznelson.Limit
open Set Filter Topology TopologicalSpace MeasureTheory
open Palette Reading
open scoped Tower.Chain ENNReal

variable {Y : Type} [TopologicalSpace Y] {T : System Y} {u : ℕ → Y}

def Frequency (T : System Y) (u : ℕ → Y) (A : Set Y) (r : ℝ≥0∞) :=
  ∃ m : ℕ, 0 < m ∧ ∀ᶠ n in atTop, ∀ a : ℤ,
    ∑ i ∈ Finset.range m, (A.indicator (fun _ => (1:ℝ))) (T i (T a (u n))) ≤ r.toReal * m

theorem upper {A : Set Y} (ha : IsOpen A) (m : ℕ) (b : ℝ) :
    IsClosed {x : Y | ∑ i ∈ Finset.range m,
      (A.indicator (fun _ => (1:ℝ))) (T i x) ≤ b} := by
  have h (i : ℕ) : LowerSemicontinuous
      (fun x => A.indicator (fun _ => (1:ℝ)) (T i x)) := by
    exact (ha.preimage (T.cont i)).lowerSemicontinuous_indicator zero_le_one
  exact (lowerSemicontinuous_sum (a:=Finset.range m) (fun i _ => h i)).isClosed_preimage b

namespace Core
variable [MeasurableSpace Y] [BorelSpace Y] {C : Core T u} {μ : ProbabilityMeasure C.space}

theorem visits (hμ : C.act.InvariantLaw μ) {A : Set Y} (ha : IsOpen A) {r : ℝ≥0∞}
    (hr : Frequency T u A r) : (μ : Measure C.space) {x | x.val ∈ A} ≤ r := by
  by_cases hin : r = ∞
  · rw [hin]; exact le_top
  obtain ⟨m,hm,h⟩ := hr
  let g := A.indicator (fun _ => (1:ℝ))
  have hpre : MeasurableSet {x : C.space | x.val ∈ A} :=
    ha.measurableSet.preimage measurable_subtype_coe
  have hf : Integrable (fun x : C.space => g x.val) (μ : Measure C.space) :=
    (integrable_const (1:ℝ)).indicator hpre
  have hb (x : C.space) : avg T m g x.val ≤ r.toReal :=
    (div_le_iff₀ (by positivity : (0:ℝ) < m)).mpr (C.pass (upper ha m _) h x)

  have hi : Integrable (fun x : C.space => avg T m g x.val) (μ : Measure C.space) :=
    (integrable_finsetSum _ (fun (i : ℕ) _ => show Integrable
      (fun x : C.space => g (T i x.val)) (μ : Measure C.space) from
      (hμ i).integrable_comp_of_integrable hf)).div_const _
  have he := integral_mono hi (integrable_const _) hb
  rw [avg_integral hμ m hm hf,integral_const] at he
  have eq : (∫ x, g x.val ∂(μ : Measure C.space)) =
      (μ : Measure C.space).real {x | x.val ∈ A} := integral_indicator_one hpre
  rw [eq] at he
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) hin).mp
  simpa [Measure.real] using he

end Core

end Katznelson.Limit
end
