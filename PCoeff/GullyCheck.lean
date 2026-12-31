module

public import PCoeff.GullyUpper
public import PCoeff.GullyLower
public import PCoeff.MirrorCost

/-! # Uniform obstruction independent of the sign of the total ordinate -/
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

namespace Sea
variable {D E : Set ℝ} {A : ℝ}

open Ports Prism Prism.Hinge.Strand.Cord
variable {l h : Fin k} {B₁ B₂ : List (Fin k)}

namespace Shoal
variable {W : List (Fin k)} {c₀ : ℝ}

open Prism.Hinge.Strand.Basin.Moor.Loch.Point Cove
namespace Gully
variable {S Z : Finset (Fin k)} {τ : ℝ} {D₁ D₂ : List (Fin k)}


open Shape

def Check (p : Rows (Fin k)) (x z : Fin k → ℝ) (s u : ℝ) :=
  Uniform p x z s u ∨ Uniform (turn p) x (-z) s u

theorem Check.swap (h : Check p x z s u) : Check (turn p) x (-z) s u := by
  unfold Check
  rw [neg_neg]
  exact Or.symm h

theorem cost (hp : p.Valid) (hf : Check p x z s u)
    (hr : p.top = B₁++(i::B)++[l]) (hr' : p.bottom = B₂++C)
    (hi : i ∉ B₂) (hl' : l ∉ B₂) (ha : b ≤ height p z i) (hl : b ≤ height p z l)
    (ht : spanLen B x ∈ Icc 0 |s|) (hx : |s| ≤ x i) (hy : |s| ≤ x l)
    (hd : Dip B B₂.toFinset z (L p z i + z i) b c τ) (hc : τ ≤ b-c) :
    (|s|-spanLen B x)*τ ≤ u := by
  rcases hf with hf|hf
  · exact upper_cost hp hf hr hr' hi ha hl ht hx hy hd hc
  refine lower_cost (valid_turn hp) hf hr hr' hi hl' (by rwa [Mirror.vertical])
    (by rwa [Mirror.vertical]) ht hx hy (c:=c) ?_ hc
  have hr'' : R (turn p) (-z) i = -L p z i := Mirror.neg_pos p.top z i
  rwa [hr'',neg_neg,neg_neg]

end Gully

end Shoal


end Sea
end Riding
end Defect
end PMix.Fixed
