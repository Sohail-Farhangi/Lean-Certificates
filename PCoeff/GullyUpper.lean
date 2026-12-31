module

public import PCoeff.GullyTrap

/-! # The price of a low block on the upper row -/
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


theorem upper_cost (hp : p.Valid) (hf : Uniform p x z s u)
    (hr : p.top = B₁++(i::B)++[l]) (hr' : p.bottom = B₂++C)
    (hi : i ∉ B₂) (ha : b ≤ height p z i) (hl : b ≤ height p z l)
    (ht : spanLen B x ∈ Icc 0 |s|) (hx : |s| ≤ x i) (hy : |s| ≤ x l)
    (hd : Dip B B₂.toFinset z (L p z i + z i) b c τ) (hc : τ ≤ b-c) :
    (|s|-spanLen B x)*τ ≤ u := by
  obtain ⟨U,j,D,V,he,hD,hh,hj,hu,hU,hV⟩ := trap hd (by simpa using hi)
  have h : Path (After p.top) i (i::B) l := segment (B:=[]) hr hp.1
  have hg := (whole_row hd).upper h
  rw [← he] at h hg
  obtain ⟨h₁,o,h₂,h₃⟩ := pieces h
  have hm : L p z j = L p z i + spanLen U z := h₁.distance z
  have hm' : L p z o = L p z i + spanLen (U++j::D) z := (h₁.join h₂).distance z
  rw [← hm,← show post p z j = L p z j + z j from rfl] at hu
  rw [← hm'] at hV
  have hv := hd.pos.trans (hg j (by simp))
  have hh' := upper hp hf hr hr' hD (fun m h ↦ List.mem_toFinset.mp (hh m h))
    (by simpa using hj) ha hl (hU.upper h₁) (hV.upper h₃) hg hv (hu.trans hd.small) he ht hx hy
  rwa [min_eq_left (by linarith : τ ≤ b - post p z j)] at hh'

end Gully

end Shoal


end Sea
end Riding
end Defect
end PMix.Fixed
