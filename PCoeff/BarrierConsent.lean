module

public import PCoeff.BarrierOutside

/-! # The two possible itineraries from the left edge -/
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

omit [MeasurableEq X] [IsFiniteMeasure μ]

namespace Barrier
open Prism.Shape
variable {l h : Fin k}


def route (p : Rows (Fin k)) (z : Fin k → ℝ) (i j : Fin k) (V : List (Fin k)) (y : ℝ) :=
  let t := y - Edge.cost (height p z) V - L p z j
  Here p z j t ∧ ∃ U, Sail p z j t U i ∧ vector U = profile p i j V

def Top (p : Rows (Fin k)) (x z : Fin k → ℝ) (i : Fin k) (C : List (Fin k)) (u y : ℝ) :=
  ∃ j, R p x i+u ∈ piece p.top x j ∧
    (route p z i j [] y ∨ (j ∈ C ∧ route p z i i [j] y))

theorem clear (Z : Floor W p x z d P) (hy : y ∈ Ico 0 (L p z i)) :
    Here p z i (y-L p z i) ∧ y < height p z i := by
  have h : y < roof p z i := by unfold roof; linarith only [hy.2,Z.below i]
  rw [Here,show L p z i + (y-L p z i) = y by ring,height_roof]
  exact ⟨⟨hy.1,h⟩,h⟩

theorem consent (Z : Floor W p x z d P) (hd : 0 < d) (hz : 0 ≤ ∑ l, z l)
    (hx : Independent x) (hs : 0 ≤ s) (hj : p.jump x i = -s)
    (hu : u ∈ Ico 0 (x i)) (hy : y ∈ Ico 0 (L p z i)) :
    P (L p x i+u) y ∈ seek W (-s) (height p z i) ↔
      ∃ V j b, follows p x V (R p x i+u) b ∧ b ∈ piece p.top x j ∧ route p z i j V y := by
  have he : L p z i + (y-L p z i) = y := by ring
  have hh : P (L p x i+u) y = cell P p x z i u (y-L p z i) := by rw [cell,he]
  rw [hh]
  have hr := (clear Z hy).1
  constructor
  · intro hg
    obtain ⟨V,j,v,t,hf,hv,ht,ht',_⟩ := arrival Z hu hy.1
    have h := (agree Z hd hz hx hs hj hu hv hr ht hf (by rw [he]; exact ht')).mp hg
    subst t
    exact ⟨V,j,_,hf,cell_piece hv,ht,h⟩
  rintro ⟨V,j,b,hf,hb,ht,h⟩
  let v := b - L p x j
  have hv : v ∈ Ico 0 (x j) := by
    change b ∈ Ico (L p x j) (L p x j+x j) at hb
    exact ⟨sub_nonneg.mpr hb.1,sub_lt_iff_lt_add'.mpr hb.2⟩
  rw [show b = L p x j+v by unfold v; ring] at hf
  exact (agree Z hd hz hx hs hj hu hv hr ht hf (by rw [he])).mpr h

end Barrier

end Riding

end Defect

end PMix.Fixed
