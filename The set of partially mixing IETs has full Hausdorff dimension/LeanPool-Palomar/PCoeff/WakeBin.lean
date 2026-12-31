module

public import PCoeff.WakeWhole

/-! # Endpoint hits in one time bin determine a jump difference -/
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


theorem time_bin (hτ : 0 < τ) (ht : t < N*τ) (hr : r ∈ Icc 0 t) :
    ∃ m : Fin N, m.val*τ ≤ r ∧ r < (m.val+1)*τ := by
  have h₀ := div_nonneg hr.1 hτ.le
  exact ⟨⟨⌊r/τ⌋₊,(Nat.floor_lt h₀).mpr ((div_lt_iff₀ hτ).mpr (hr.2.trans_lt ht))⟩,
    (le_div_iff₀ hτ).mp (Nat.floor_le h₀),(div_lt_iff₀ hτ).mp (Nat.lt_floor_add_one _)⟩

def Seen (W : Axes μ) (P : ℝ → ℝ → X) (p : Rows (Fin k)) (x : Fin k → ℝ)
    (i : Fin k) (y τ u : ℝ) (j : Fin k × Fin N) :=
  ∃ r, j.2.val * τ ≤ r ∧ r < (j.2.val+1)*τ ∧
    W.V.move r (P (L p x i+u) y) = P (L p x j.1) 0

theorem collide (Z : Floor W p x z d P) (hu : room (x i)
    (buffer |p.jump x i| (height p z i) τ) u) (hv : v ∈ Ico 0 (x i))
    (hy : y ∈ Ico 0 (height p z i)) {j : Fin k × Fin N}
    (h₁ : Seen W P p x i y τ u j) (h₂ : Seen W P p x i y τ v j) :
    ∃ n : ℤ, v-u = n*p.jump x i := by
  obtain ⟨a,ha,ha',he⟩ := h₁
  obtain ⟨b,hb,hb',hf⟩ := h₂
  apply whole Z hu hv hy (r:=a-b)
  · rw [abs_le]; constructor <;> linarith only [ha,ha',hb,hb']
  apply (W.V.move b).injective
  rw [← W.V.add,sub_add_cancel,he,hf]

end Wake
end Riding
end Defect
end PMix.Fixed
