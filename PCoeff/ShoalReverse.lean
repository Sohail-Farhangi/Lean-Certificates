module

public import PCoeff.ShoalBarrier

/-! # Testing a lower group against the two rows -/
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

theorem lower (hp : p.Valid) (hf : Uniform p x z s u)
    (hr : p.bottom = B₁++(i::B)++[l]) (hr' : p.top = B₂++C)
    (hw : W ≠ []) (hw' : ∀ n ∈ W, n ∈ B₂) (h₀ : j ∉ B₂) (hl' : l ∉ B₂)
    (hi : b ≤ height p z i) (hl : b ≤ height p z l)
    (hU : ∀ m ∈ U, b ≤ Under.post p z m) (hV : ∀ m ∈ V, b ≤ Under.post p z m)
    (hc : ∀ m ∈ U++(j::W)++V, c₀ ≤ Under.post p z m)
    (hj : 0 ≤ Under.post p z j) (hj' : Under.post p z j ≤ b)
    (heq : U++(j::W)++V = i::B) (ht : spanLen B x ∈ Icc 0 |s|)
    (hx : |s| ≤ x i) (hy : |s| ≤ x l) :
    (|s|-spanLen B x) * min c₀ (b-Under.post p z j) ≤ u := by
  have h : Path (After p.bottom) i (i::B) l := segment (B:=[]) hr hp.2.1
  rw [← heq] at h
  obtain ⟨hu,o,he,hv⟩ := pieces h
  refine lower_price hp hf hu he hv hw ?_ hi hl hU hV hc hj hj' heq ht hx hy
  intro n hn
  exact barrier_under hp hr' h₀ (hw' _ hn) ⟨_,hr⟩ hl'

end Shoal


end Sea
end Riding
end Defect
end PMix.Fixed
