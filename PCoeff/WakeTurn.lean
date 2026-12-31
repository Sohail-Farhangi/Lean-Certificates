module

public import PCoeff.WakeGrid
public import PCoeff.WakeMargins

/-! # Every visit can be moved to a sampled interior point -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed









namespace Defect
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X] {μ : Measure X} [IsFiniteMeasure μ]
  {W : Axes μ} {k : ℕ} {p : Rows (Fin k)} {x z : Fin k → ℝ} {i j : Fin k}
  {d K M s t a b u v y : ℝ} {P : ℝ → ℝ → X}

open PMix.Fixed.Order
variable {m : Marks p} {g e : ℝ}

open scoped Matrix
variable {f : Fin k → ℝ} {hm : Measurable (Function.uncurry P)}
  {Z : Floor W p x z d P} {q : X} {r : ℝ} {w : List (Fin k)}


variable {r₀ : Rows (Fin k)} {e₀ : Arrow (Fin k)} {A : Set X} {G F : Set ℝ}
  {a₀ b₀ z₀ : Fin k → ℝ} {j₀ i₀ : Fin k} {s₀ : ℝ}

namespace Riding

open Prism.Hinge.Strand PMix.Sectors
variable {H : Motion X} {B C : List (Fin k)} {o : Fin k}

open Prism.Hinge
variable {c : ℝ} {U V : List (Fin k)}

open Absolute.Frame PMix.Window
variable {n m₁ : Fin k}


namespace Wake
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]


theorem turn (hτ : 0 < τ) (ht : 3*τ ≤ t) (hN : 3*t < N*τ) (hr : r ∈ Icc 0 t)
    (hu : u ∈ Ico 0 b) (hy : y ∈ Ico 0 h) (he : e+|g| ≤ 2*(τ/h*|g|))
    (hw : 10*(τ/h*|g|) < b) :
    ∃ (j : Fin N) (n : ℤ), room b e (u+n*g) ∧
      y+(2*t-r-j.val*τ)-n*h ∈ Ico 0 h := by
  have hh := hy.1.trans_lt hy.2
  have hi (s : ℝ) : ∃ n : ℤ, y+s-n*h ∈ Ico 0 h ∧ |(n:ℝ)*g - s*(g/h)| ≤ |g| := by
    obtain ⟨n,hn,ha⟩ := index hy s
    refine ⟨n,hn,?_⟩
    rw [show (n:ℝ)*g - s*(g/h) = (n-s/h)*g by ring,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) ha.le
  obtain ⟨⟨j,hj⟩,⟨l,hl⟩⟩ := reach hτ ht hN hr (g/h)
  rw [abs_div,abs_of_pos hh,show τ*(|g|/h) = τ/h*|g| by ring] at hj hl
  rcases le_total (2*u) b with h|h
  · obtain ⟨n,hn,hj'⟩ := hi (2*t-r-j.val*τ)
    rw [abs_le] at hj'
    exact ⟨j,n,by constructor <;> linarith only [hj.1,hj.2,hj'.1,hj'.2,hu.1,he,hw,h],hn⟩
  obtain ⟨n,hn,hl'⟩ := hi (2*t-r-l.val*τ)
  rw [abs_le] at hl'
  exact ⟨l,n,by constructor <;> linarith only [hl.1,hl.2,hl'.1,hl'.2,hu.2,he,hw,h],hn⟩

end Wake
end Riding
end Defect
end PMix.Fixed
