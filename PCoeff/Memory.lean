module

public import PCoeff.Atom

/-! # From a local memory estimate to a gap contraction -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Rare

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

open Pressure
variable {ι : Type*} {W : Window ι X} {j n : ℕ} {C q δ : ℝ}


/-- A past and future are separated by at least g unused coordinates. -/
def Sep (μ : Measure X) (W : Window ι X) (g : ℕ) (D : ℝ) : Prop :=
  ∀ {a b c d U V}, Cylinder W.letters a b U → Cylinder W.letters c d V →
    b + g < c → |μ.real (U ∩ V) - μ.real U * μ.real V| ≤ D * μ.real V

/-- Uniform memory loss once a particular intervening word is specified.
There is no mixing hypothesis as the distance between two events increases. -/
structure Memory (μ : Measure X) (W : Window ι X) (δ : ℝ) (e : ℕ → ℝ) : Prop where
  pos : 0 < δ
  small : δ ≤ 1
  nonneg : ∀ n, 0 ≤ e n
  decay : Tendsto e atTop (𝓝 0)
  meas : ∀ {a b U}, Cylinder W.letters a b U → MeasurableSet U
  positive : ∀ (l : ℤ) {n : ℕ} (w : Word ι n), 0 < μ.real (atom W l w)
  lower : ∀ {c d V}, Cylinder W.letters c d V → ∀ n (w : Word ι n),
    δ * μ.real V * μ.real (atom W (c-n) w) ≤ μ.real (V ∩ atom W (c-n) w)
  memory : ∀ {a b c d U V}, Cylinder W.letters a b U → Cylinder W.letters c d V →
    ∀ n (w : Word ι n), b < c-n →
    let E := atom W (c-n) w
    |μ.real (U ∩ V ∩ E) * μ.real E - μ.real (U ∩ E) * μ.real (V ∩ E)| ≤
      e n * μ.real (V ∩ E) * μ.real E

variable {δ D : ℝ} {e : ℕ → ℝ}

theorem Memory.contract [Countable ι] (M : Memory μ W δ e) (g n : ℕ)
    (h : Sep μ W g D) : Sep μ W (g+n) (e n + (1-δ)*D) := by
  intro a b c d U V hu hv hl
  have hm : ∀ w : Word ι n, MeasurableSet (atom W (c-n) w) :=
    fun w ↦ M.meas (cyl_atom _ w)
  refine buffer_sum (δ := δ) (all_atoms hm) (atom_sum (M.meas hu) hm)
    (atom_sum (M.meas hv) hm) (atom_sum ((M.meas hu).inter (M.meas hv)) hm)
    (M.positive _) (M.lower hv n) ?_ ?_
  · exact fun w ↦ h hu (cyl_atom _ w) (by omega)
  exact fun w ↦ M.memory hu hv n w (by omega)

theorem sep_one (μ : Measure X) [IsProbabilityMeasure μ] (W : Window ι X) (g : ℕ) :
    Sep μ W g 1 := by
  intro a b c d U V _ _ _
  rw [one_mul]
  have h₁ := mul_le_of_le_one_left (measureReal_nonneg (μ := μ) (s := V)) (real_one μ U)
  have h₂ := measureReal_mono (μ := μ) (show U ∩ V ⊆ V from inter_subset_right)
  have h₃ := mul_nonneg (measureReal_nonneg (μ := μ) (s := U)) (measureReal_nonneg (μ := μ) (s := V))
  exact abs_le.mpr (by constructor <;> linarith only [h₁,h₂,h₃,measureReal_nonneg (μ := μ) (s := U ∩ V)])

end Rare
end PMix.Fixed
