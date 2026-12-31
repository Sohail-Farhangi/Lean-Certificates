module

public import PCoeff.ReedThrough
public import PCoeff.ChimeClose

/-! # Reading a label from a wrapped return displacement -/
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


def Distinct (p : Rows (Fin k)) (x : Fin k → ℝ) (i j : Fin k) :=
  ∀ l, l ≠ i → ∀ m : ℤ, p.jump x j = p.jump x l+m*p.jump x i → l = j

theorem read (Z : Floor W p x z d P) (h : Rail p i)
    (hx : Independent x) (hg : |p.jump x i| ≤ x i) (hg' : 0 < |p.jump x i|)
    (hd : Distinct p x i j) (hl : l ≠ i)
    (hu : u ∈ Ico 0 (x i)) (hv : v ∈ piece p.top x l)
    (hv' : v = u+m₂*p.jump x i)
    (hb : b = p.jump x j+m₃*p.jump x i)
    (hw : u+b ∈ Ico 0 (x i)) (hr : Run W P p x i false u (u+b) r 1) :
    l = j := by
  obtain ⟨w,hw',n,hn⟩ := Chime.wrap hg' 0 (p.jump x l) u
  rw [zero_add] at hw'
  have hw₁ : w ∈ Ico 0 (x i) := ⟨hw'.1,hw'.2.trans_le hg⟩
  have hh := through Z h hg hl hu hv hv' hw₁
    (by linarith only [hn] : w = u+(p.jump x l+n*p.jump x i))
  obtain ⟨m,hm⟩ := hr.wrap Z hx hg hg' (facing h Z.widths) hw hw₁ hh
  apply hd l hl (n+m-m₃)
  rw [Int.cast_sub,Int.cast_add,sub_mul,add_mul]
  linarith only [hm,hb,hn]

end Reed
end Riding
end Defect
end PMix.Fixed
