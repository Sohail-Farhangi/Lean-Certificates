module

public import PCoeff.ReedBack
public import PCoeff.ChimeRolled

/-! # A return through a prescribed label, preceded and followed by turns -/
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


theorem through (Z : Floor W p x z d P) (h : Rail p i) (hg : |p.jump x i| ≤ x i)
    (hj : j ≠ i) (hu : u ∈ Ico 0 (x i)) (hv : v ∈ piece p.top x j)
    (hv' : v = u+m₂*p.jump x i) (hw : w₁ ∈ Ico 0 (x i))
    (hw' : w₁ = u+(p.jump x j+m₃*p.jump x i)) :
    Run W P p x i false u w₁ (height p z j+m₃*height p z i) 1 := by
  obtain ⟨h₁,h₂⟩ := back Z h hg hj hv
  change L p x j ≤ v ∧ v < L p x j + x j at hv
  have ht : v-L p x j ∈ Ico 0 (x j) :=
    ⟨sub_nonneg.mpr hv.1,by linarith only [hv.2]⟩
  have hs := across Z hg (facing h Z.widths) hj h₁ ht h₂
    (by rw [zero h]; ring) (by rw [jump h,show p.jump x j = R p x j-L p x j by rfl]; ring)
  have he : w₁ = v + (p.jump x j + p.jump x i) + ((m₃-m₂-1:ℤ):ℝ)*p.jump x i := by
    rw [Int.cast_sub,Int.cast_sub,Int.cast_one,hv',hw']
    ring
  have hl := ((Run.roll Z hu h₁ hv' false).join hs).join (Run.roll Z h₂ hw he false)
  rw [Int.cast_sub,Int.cast_sub,Int.cast_one,
    show m₂*height p z i+(height p z i+height p z j) +
      ((m₃:ℝ)-m₂-1)*height p z i = height p z j+m₃*height p z i by ring,
    zero_add,add_zero] at hl
  exact hl

end Reed
end Riding
end Defect
end PMix.Fixed
