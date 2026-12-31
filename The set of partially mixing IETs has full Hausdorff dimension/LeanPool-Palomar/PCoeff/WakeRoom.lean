module

public import PCoeff.WakeRoll

/-! # Distance to the nearest return index and safe interior margins -/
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


theorem index (hy : y ∈ Ico 0 h) (r : ℝ) :
    ∃ n : ℤ, y+r-n*h ∈ Ico 0 h ∧ |(n:ℝ) - r/h| < 1 := by
  have hh := hy.1.trans_lt hy.2
  let n := ⌊(y+r)/h⌋
  have ha : (n:ℝ)*h ≤ y+r := (le_div_iff₀ hh).mp (Int.floor_le _)
  have hb : y+r < ((n:ℝ)+1)*h := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one _)
  refine ⟨n,⟨sub_nonneg.mpr ha,by linarith only [hb]⟩,?_⟩
  apply (mul_lt_mul_iff_left₀ hh).mp
  rw [← abs_of_pos hh,← abs_mul,abs_of_pos hh,sub_mul,div_mul_cancel₀ _ hh.ne',abs_lt]
  constructor <;> linarith only [ha,hb,hy.1,hy.2]

def room (b e u : ℝ) : Prop := e ≤ u ∧ u+e < b

theorem room.shift {e' : ℝ} (hu : room b e u) (ha : |a| + e' ≤ e) :
    room b e' (u+a) := by
  exact ⟨by linarith only [hu.1,ha,neg_le_abs a],by linarith only [hu.2,ha,le_abs_self a]⟩

theorem room.mem (hu : room b e u) (he : 0 ≤ e) : u ∈ Ico 0 b :=
  ⟨he.trans hu.1,lt_of_le_of_lt (le_add_of_nonneg_right he) hu.2⟩

end Wake
end Riding
end Defect
end PMix.Fixed
