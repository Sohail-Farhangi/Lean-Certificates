module

public import PCoeff.GullyCheck
public import PCoeff.GullyRecognize

/-! # Either a short upper prefix or a separate exterior sum -/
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


theorem alternatives (hp : p.Valid) (hf : Check p x z s u) (hz : z ∈ cone p)
    (hr : p.top = B₁++(i::B)++[l]) (hr' : p.bottom = B₂++C)
    (hi : i ∉ B₂) (hl' : l ∉ B₂) (ha : 2*c ≤ height p z i) (hl : 2*c ≤ height p z l)
    (ht : spanLen B x ∈ Icc 0 |s|) (hx : |s| ≤ x i) (hy : |s| ≤ x l)
    (he : ∃ n ∈ B, n ∈ B₂.toFinset) (hc : 0 ≤ c) (hτ : 0 ≤ τ)
    (hv : ∀ m ∈ B, m ∈ B₂.toFinset → |z m| ≤ c ∧ position p.top z m ≤ c)
    (hv' : u < (|s|-spanLen B x)*τ) :
    (∃ n ∈ B++[l], |position p.top z n| ≤ τ) ∨
      ∃ Z ⊆ B.toFinset \ B₂.toFinset, Z.Nonempty ∧ |∑ m ∈ Z, z m| ≤ 2*c+k*c := by
  by_contra! hn
  have hs : Stand B B₂.toFinset z c := fun Z hZ hZ' ↦ hn.2 _ hZ hZ'
  have hh (n) (hm : n ∈ B++[l]) : τ ≤ position p.top z n := by
    have hb : 0 ≤ position p.top z n := hz.1 n
    rw [← abs_of_nonneg hb]
    exact (hn.1 _ hm).le
  have hd := recognize hr hp.1 he hc hτ hh hv hs
  obtain ⟨n,h₁,h₂⟩ := he
  have hw := (hh n (List.mem_append_left _ h₁)).trans (hv n h₁ h₂).2
  exact hv'.not_ge (cost hp hf hr hr' hi hl' ha hl ht hx hy hd (by linarith))

end Gully

end Shoal


end Sea
end Riding
end Defect
end PMix.Fixed
