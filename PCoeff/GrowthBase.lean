module

public import PCoeff.CountBudget

/-! # A calculus of polynomial costs in the roof exponential -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Pressure
open Real
variable {ι : Type} {r f g : ι → ℝ}


def Grows (r f : ι → ℝ) :=
  ∃ B b : ℝ, 0 ≤ B ∧ 0 ≤ b ∧ ∀ i, 0 ≤ r i → 0 ≤ f i ∧ f i ≤ B * exp (b * r i)

theorem Grows.mono (h : Grows r g) (he : ∀ i, 0 ≤ f i ∧ f i ≤ g i) : Grows r f := by
  obtain ⟨B,b,hB,hb,hh⟩ := h
  exact ⟨B,b,hB,hb,fun i hi ↦ ⟨(he i).1,(he i).2.trans (hh i hi).2⟩⟩

theorem Grows.const (r : ι → ℝ) {c : ℝ} (hc : 0 ≤ c) : Grows r (fun _ ↦ c) :=
  ⟨c,0,hc,le_rfl,by simp [hc]⟩

theorem Grows.base (r : ι → ℝ) : Grows r (fun i ↦ exp (r i)) :=
  ⟨1,1,zero_le_one,zero_le_one,by simp [exp_pos _ |>.le]⟩

theorem Grows.mul (h : Grows r f) (g' : Grows r g) : Grows r (fun i ↦ f i * g i) := by
  obtain ⟨B,b,hB,hb,h⟩ := h
  obtain ⟨D,d,hD,hd,g'⟩ := g'
  refine ⟨B*D,b+d,mul_nonneg hB hD,add_nonneg hb hd,fun i hi ↦ ?_⟩
  obtain ⟨hf,hf'⟩ := h i hi
  obtain ⟨hg,hg'⟩ := g' i hi
  refine ⟨mul_nonneg hf hg,(mul_le_mul hf' hg' hg (hf.trans hf')).trans_eq ?_⟩
  rw [add_mul,exp_add]
  ring

end Pressure

end PMix.Fixed
