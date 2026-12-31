module

public import PCoeff.WakeLand
public import PCoeff.WakeRoom

/-! # Points on the same short orbit segment differ by whole jumps -/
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


def buffer (g h τ : ℝ) := (τ/h+1)*g

theorem drift_bound {n : ℤ} (hh : 0 < h) (hr : |r| ≤ τ) (hn : |(n:ℝ)-r/h| < 1) :
    |(n:ℝ)*g| ≤ buffer |g| h τ := by
  have ha := abs_add_le ((n:ℝ)-r/h) (r/h)
  rw [sub_add_cancel,abs_div,abs_of_pos hh] at ha
  unfold buffer
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  linarith only [ha,hn,div_le_div_of_nonneg_right hr hh.le]

theorem whole (Z : Floor W p x z d P) (hu : room (x i)
    (buffer |p.jump x i| (height p z i) τ) u) (hv : v ∈ Ico 0 (x i))
    (hy : y ∈ Ico 0 (height p z i)) (hr : |r| ≤ τ)
    (he : W.V.move r (P (L p x i+u) y) = P (L p x i+v) y) :
    ∃ n : ℤ, v-u = n*p.jump x i := by
  obtain ⟨n,ha,hb⟩ := index hy r
  have hc := drift_bound (g:=p.jump x i) (Z.high i) hr hb
  have hd := (hu.shift (a:=n*p.jump x i) (e':=0) (by rwa [add_zero])).mem le_rfl
  have hu' := hu.mem ((abs_nonneg _).trans hc)
  rw [land Z hu' hd] at he
  rw [height_roof] at ha hy he
  have he' : L p x i+(u+↑n*p.jump x i) = L p x i+v := by
    rcases le_total y (y+r-↑n*roof p z i) with h|h
    · exact (unique_of_le Z (cell_piece hd) (cell_piece hv) ha hy he h).1
    exact (unique_of_le Z (cell_piece hv) (cell_piece hd) hy ha he.symm h).1.symm
  exact ⟨n,by linarith only [he']⟩

end Wake
end Riding
end Defect
end PMix.Fixed
