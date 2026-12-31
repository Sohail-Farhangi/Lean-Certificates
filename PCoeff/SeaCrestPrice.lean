module

public import PCoeff.SeaSplit

/-! # Price of the lowest corner on a wrapping path -/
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

namespace Crest

theorem price (hp : p.Valid) (hs : Solitary p) (hf : Uniform p x z s u)
    (h : Path (edge p) i U j) (he : edge p j o)
    (hv : Path (edge p) o V l) (hd : avoids p (j::V))
    (ht : ∀ a, 0 ≤ a → a < b → reaches p z i l (U++j::V) (a-L p z i))
    (hU : ∀ a < b, low z (a-L p z i) U)
    (hV : ∀ a < b, low z (a-L p z i-spanLen (U++[j]) z) V)
    (hc : c = L p z i+spanLen (U++[j]) z) (hj : 0 ≤ c) (hj' : c ≤ b)
    (hw : U++j::V = i::B) (ht' : spanLen B x ∈ Icc 0 |s|)
    (hx : |s| ≤ x i) (hy : |s| ≤ x l) :
    (|s| - spanLen B x) * min c (b-c) ≤ u := by
  have hh := hf i l (U++j::V)
  have hg := gap hp hs h he hv hd ht hU hV hc hj hj'
  rw [hw,wide_gap hx hy ht'.1] at hh
  rw [hw] at hg
  exact (mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr ht'.2)).trans hh

end Crest

end Sea
end Riding
end Defect
end PMix.Fixed
