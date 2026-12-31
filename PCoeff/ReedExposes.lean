module

public import PCoeff.ReedRead
public import PCoeff.ReedAlign

/-! # A label with distinct displacement exposes a whole return branch -/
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


namespace Reed
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet PathCost
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open Prism RankBand.Harbor RankBand.Harbor.Flint Prism.Hinge.Strand.Gate Traverse.Region Matrix
variable {n₁ : ℕ}

open Windward
variable {n₂ : ℤ} {ε : ℝ}

open Gust Meter
variable {s₂ t₂ t₁ : ℝ} {j₁ : ℤ}

open Chime Mosaic
variable {m₂ m₃ : ℤ}


theorem exposes (Z : Floor W p x z d P) (h : Rail p i)
    (hx : Independent x) (hg : 8*|p.jump x i| ≤ x i) (hg' : 0 < |p.jump x i|)
    (hj : j ≠ i) (hd : Distinct p x i j) :
    ∃ a b r : ℝ, Branch W P p x i a b r (x j) := by
  obtain ⟨a,b,ha,hb,⟨m,hm⟩,n,hn⟩ := align hg hg' j
  have hl : x j ≤ |p.jump x i| := by
    rw [gap h Z.widths]; exact h.small Z.widths hj
  have hi : |p.jump x i| ≤ x i := by linarith only [hg,hg']
  let r := height p z j + n*height p z i
  have H (u : ℝ) (hu : u ∈ Ico a (a+x j)) : Run W P p x i false u (u+b) r 1 := by
    obtain ⟨h₀,h₁⟩ := inside hg hg' ha hb
      (Ico_subset_Ico_right (add_le_add le_rfl hl) hu)
    have ht : u-a+L p x j ∈ piece p.top x j := by
      change L p x j ≤ _ ∧ _ < L p x j+x j
      constructor <;> linarith only [hu.1,hu.2]
    exact through Z h hi hj h₀ ht (m₂:=-m)
      (by rw [Int.cast_neg,neg_mul]; linarith only [hm]) h₁ (congrArg (u+·) hn)
  refine ⟨a,b,r,ha,hb,⟨(Z.widths j).le,hl⟩,fun u hu ↦ (H u hu).1,?_⟩
  intro u hu he
  obtain ⟨l,h₀,h₁,v,h₂,t',h₃⟩ := another h Z.widths hg' hj hm hu
  obtain ⟨h₄,h₅⟩ := inside hg hg' ha hb
    (Ico_subset_Ico_left (le_add_of_nonneg_right (Z.widths j).le) hu)
  apply h₁
  have h₆ := (H a ⟨le_rfl,lt_add_of_pos_right _ (Z.widths _)⟩).2
  rw [add_sub_cancel_left] at h₆
  exact read Z h hx hi hg' hd h₀ h₄ h₂ h₃ hn h₅ (r:=r)
    ⟨he,by rw [add_sub_cancel_left]; exact h₆⟩

end Reed
end Riding
end Defect
end PMix.Fixed
