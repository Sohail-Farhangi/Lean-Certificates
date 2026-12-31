module

public import PCoeff.Memory

/-! # Vanishing dependence across growing gaps -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Rare

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

open Pressure
variable {ι : Type*} {W : Window ι X} {j n : ℕ} {C q δ : ℝ}


def best (μ : Measure X) (W : Window ι X) (g : ℕ) :=
  sInf {D | 0 ≤ D ∧ Sep μ W g D}

variable {δ D : ℝ} {e : ℕ → ℝ} {g : ℕ}

omit [IsProbabilityMeasure μ] in
theorem Sep.best_le (h : Sep μ W g D) (hD : 0 ≤ D) : best μ W g ≤ D :=
  csInf_le ⟨0,fun _ h ↦ h.1⟩ ⟨hD,h⟩

theorem best_nn (μ : Measure X) [IsProbabilityMeasure μ] (W : Window ι X) (g : ℕ) :
    0 ≤ best μ W g :=
  le_csInf ⟨1,zero_le_one,sep_one μ W g⟩ fun _ h ↦ h.1

theorem best_sep (μ : Measure X) [IsProbabilityMeasure μ] (W : Window ι X) (g : ℕ) :
    Sep μ W g (best μ W g) := by
  intro a b c d U V hu hv hl
  rcases (measureReal_nonneg (μ := μ) (s := V)).eq_or_lt with h | h
  · simpa only [← h,mul_zero] using sep_one μ W g hu hv hl
  apply (div_le_iff₀ h).mp
  exact le_csInf ⟨1,zero_le_one,sep_one μ W g⟩
    fun _ h' ↦ (div_le_iff₀ h).mpr (h'.2 hu hv hl)

theorem best_anti (μ : Measure X) [IsProbabilityMeasure μ] (W : Window ι X) :
    Antitone (best μ W) := by
  intro i j hij
  refine Sep.best_le ?_ (best_nn μ W i)
  intro a b c d U V hu hv hl
  exact best_sep μ W i hu hv (by omega)

theorem Memory.mixes [Countable ι] (M : Memory μ W δ e) :
    Tendsto (best μ W) atTop (𝓝 0) := by
  let b := ⨅ n, best μ W n
  have h₁ : BddBelow (range (best μ W)) := ⟨0,by
    rintro _ ⟨i,rfl⟩; exact best_nn μ W i⟩
  have ht : Tendsto (best μ W) atTop (𝓝 b) := tendsto_atTop_ciInf (best_anti μ W) h₁
  have hb : 0 ≤ b := ge_of_tendsto ht (Eventually.of_forall (best_nn μ W))
  have h : b ≤ 0 + (1-δ)*b := by
    refine ge_of_tendsto (M.decay.add (ht.const_mul (1-δ))) (Eventually.of_forall fun g ↦ ?_)
    refine (ciInf_le h₁ (g+g)).trans ?_
    exact Sep.best_le (M.contract g g (best_sep μ W g))
      (add_nonneg (M.nonneg g) (mul_nonneg (sub_nonneg.mpr M.small) (best_nn μ W g)))
  have h0 : b = 0 := le_antisymm (by nlinarith only [h,M.pos]) hb
  rwa [h0] at ht

end Rare
end PMix.Fixed
