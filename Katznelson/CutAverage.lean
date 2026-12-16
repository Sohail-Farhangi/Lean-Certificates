module
public import Katznelson.CutReader

/-! Uniform finite-window bounds pass to the integral of every invariant law on a minimal limit. -/
@[expose] public section
noncomputable section
namespace Katznelson.Limit
open Set Filter Topology TopologicalSpace MeasureTheory
open Palette Reading
open scoped Tower.Chain ENNReal

variable {Y : Type} [TopologicalSpace Y] {T : System Y} {u : ℕ → Y}

def avg (T : System Y) (m : ℕ) (f : Y → ℝ) (x : Y) :=
  (∑ i ∈ Finset.range m, f (T i x)) / m

theorem avg_cont {f : Y → ℝ} (hf : Continuous f) (m : ℕ) : Continuous (avg T m f) :=
  (continuous_finsetSum (Finset.range m) (fun i _ => hf.comp (T.cont i))).div_const _

def Envelope (T : System Y) (u : ℕ → Y) (f : Y → ℝ) (ε : ℝ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ᶠ n in atTop, ∀ t : ℤ, |avg T m f (T t (u n))| ≤ ε

namespace Core
variable [MeasurableSpace Y] [BorelSpace Y] {C : Core T u} {μ : ProbabilityMeasure C.space}

theorem avg_integral (hμ : C.act.InvariantLaw μ) (m : ℕ) (hm : 0 < m)
    {f : Y → ℝ} (hf : Integrable (fun x : C.space => f x.val) (μ : Measure C.space)) :
    (∫ x, avg T m f x.val ∂(μ : Measure C.space)) =
      ∫ x, f x.val ∂(μ : Measure C.space) := by
  let g (x : C.space) := f x.val
  have hi (i : ℕ) : Integrable (fun x : C.space => f (T i x.val)) (μ : Measure C.space) :=
    (hμ i).integrable_comp_of_integrable hf
  have he (i : ℕ) : (∫ x, f (T i x.val) ∂(μ : Measure C.space)) =
      ∫ x, f x.val ∂(μ : Measure C.space) :=
    (hμ i).integral_comp (C.act.homeo i).measurableEmbedding g
  unfold avg
  rw [integral_div,integral_finsetSum _ (fun i _ => hi i)]
  simp only [he,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)

variable [CompactSpace Y]

theorem average_bound (hμ : C.act.InvariantLaw μ) {f : Y → ℝ} {ε : ℝ}
    (hf : Continuous f) (h : Envelope T u f ε) :
    |∫ x, f x.val ∂(μ : Measure C.space)| ≤ ε := by
  obtain ⟨m,hm,he⟩ := h
  have ha := avg_cont (T:=T) hf m
  have hi : Integrable (fun x : C.space => avg T m f x.val) (μ : Measure C.space) :=
    (ha.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← avg_integral hμ m hm ((hf.comp continuous_subtype_val).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  apply abs_integral_le_integral_abs.trans
  have hb := integral_mono hi.abs (integrable_const ε)
    (fun x => C.pass (isClosed_le ha.abs continuous_const) he x)
  simpa using hb

end Core

end Katznelson.Limit
end
