module

public import PCoeff.ShoalLower

/-! # Quantitative obstruction to passage on the lower side -/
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

theorem lower_price (hp : p.Valid) (hf : Uniform p x z s u) (h : Path (After p.bottom) i U j)
    (he : Path (After p.bottom) j (j::W) o) (hv : Path (After p.bottom) o V l)
    (hw : W ≠ []) (hn : ∀ n ∈ W, ¬ Crest.edge p j n)
    (hi : b ≤ height p z i) (hl : b ≤ height p z l)
    (hU : ∀ m ∈ U, b ≤ Under.post p z m) (hV : ∀ m ∈ V, b ≤ Under.post p z m)
    (hc : ∀ m ∈ U++(j::W)++V, c₀ ≤ Under.post p z m)
    (hj : 0 ≤ Under.post p z j) (hj' : Under.post p z j ≤ b)
    (heq : U++(j::W)++V = i::B) (ht : spanLen B x ∈ Icc 0 |s|)
    (hx : |s| ≤ x i) (hy : |s| ≤ x l) :
    (|s|-spanLen B x) * min c₀ (b-Under.post p z j) ≤ u := by
  have hh := hf i l (U++(j::W)++V)
  have hg := lower_threshold hp h he hv hw hn hi hl hU hV hc hj hj'
  rw [heq,wide_gap hx hy ht.1] at hh
  rw [heq] at hg
  exact (mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr ht.2)).trans hh

end Shoal


end Sea
end Riding
end Defect
end PMix.Fixed
