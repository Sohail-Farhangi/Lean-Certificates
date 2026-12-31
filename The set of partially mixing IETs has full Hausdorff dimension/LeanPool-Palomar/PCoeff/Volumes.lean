module

public import PCoeff.Profile
public import PCoeff.Data

/-! # Comparing volume on a cylinder union with its word weight -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Rare

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

open Pressure
variable {ι : Type*} {W : Window ι X} {j n : ℕ} {C q δ : ℝ}


structure Volumes (μ : Measure X) (G : Gauge ι) (W : ℝ → Window ι X) where
  lo : ℝ
  hi : ℝ
  pos : 0 < lo
  pos' : 0 < hi
  below : ∀ u n (l : ℤ) (E : Set (Word ι n)),
    lo * μ.real (block (W u) n l ⁻¹' E) ≤ G.mass E G.b
  above : ∀ u n (l : ℤ) (E : Set (Word ι n)),
    G.mass E G.b ≤ hi * μ.real (block (W u) n l ⁻¹' E)

variable {G : Gauge ι} {L : ℝ → Window ι X}

omit [IsProbabilityMeasure μ] in
theorem Volumes.ambiguity (V : Volumes μ G L) (D : Data G L) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ j i, μ.real (ambig (L u) j i) ≤ D.decay^j := by
  filter_upwards [D.band V.lo V.pos] with u h j i
  apply le_of_mul_le_mul_left _ V.pos
  refine (V.below u _ ((i:ℤ)-j) ((L u).bad j)).trans ?_
  refine (G.mass_mono (left_mem_Icc.mpr G.ab.le) (right_mem_Icc.mpr G.ab.le) G.ab.le _).trans ?_
  refine le_trans ?_ (h j)
  exact le_mul_of_one_le_left (G.mass_nn _ _)
    (by linarith [G.K_ge] : 1 ≤ 2*G.K)

end Rare
end PMix.Fixed
