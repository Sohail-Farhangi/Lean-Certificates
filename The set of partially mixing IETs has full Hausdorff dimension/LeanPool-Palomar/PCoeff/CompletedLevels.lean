module

public import PCoeff.TheoremB
public import PCoeff.TheoremC

/-! # The fixed-coefficient dimensions using the completed Lebesgue measure -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Lebesgue

/-- Take the supremum over all orders *after* taking the Hausdorff dimension
in Euclidean length coordinates. Use `g = true` to require genuine cuts. -/
def Pdim (k : ℕ) (g : Bool) (u : ℝ) : ℝ≥0∞ :=
  ⨆ π : Equiv.Perm (Fin k), dimH ((EuclideanSpace.equiv (Fin k) ℝ).symm '' P π g u)

/-- The simultaneous level, with one sequence for all completed measurable sets. -/
def Ddim (k : ℕ) (g : Bool) (u : ℝ) : ℝ≥0∞ :=
  ⨆ π : Equiv.Perm (Fin k), dimH ((EuclideanSpace.equiv (Fin k) ℝ).symm '' D π g u)

theorem Pdim_eq (k : ℕ) (g : Bool) : Pdim k g = Fixed.P k g := by
  funext u
  simp only [Pdim, Fixed.P, dimension, Fixed.pm_sets]

theorem Ddim_eq (k : ℕ) (g : Bool) : Ddim k g = Fixed.D k g := by
  funext u
  simp only [Ddim, Fixed.D, dimension, Fixed.both_sets]

/-- The small positive interval of equality may depend on the number of pieces. -/
theorem theoremB_completed (k : ℕ) (hk : 4 ≤ k) :
    ∃ α₀ ∈ Ioc (0:ℝ) 1, ∀ u ∈ Ioo 0 α₀, Ddim k false u = Pdim k false u := by
  rw [Ddim_eq, Pdim_eq]
  obtain ⟨ε,hε,he⟩ := Fixed.equalityB k hk
  exact ⟨min ε 1,⟨lt_min hε one_pos,min_le_right ..⟩,fun u hu ↦
    he u ⟨hu.1,hu.2.trans_le (min_le_left ..)⟩⟩

end PMix.Lebesgue
