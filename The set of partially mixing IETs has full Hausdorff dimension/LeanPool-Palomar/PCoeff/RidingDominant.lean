module

public import PCoeff.RidingTest

/-! # Horizontal word at a return to the dominant rectangle -/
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


theorem dominant (Z : Floor W p x z d P) (hd : 0 < d) (hz : 0 ≤ ∑ l, z l)
    (hx : Independent x) (hj : p.jump x i = -s)
    (hu : u ∈ Ico 0 (x i)) (hv : v ∈ Ico 0 (x i))
    (hr : Here p z i r) (ht : Here p z i t) (hs : 0 ≤ s)
    (hf : follows p x V (R p x i + u) (L p x i + v))
    (he : W.V.move K (cell P p x z i u r) = cell P p x z i v t)
    (hg : cell P p x z i u r ∈ seek W (-s) K) :
    ∃ U, Sail p z i t U i ∧ vector U = height p (vector V) := by
  obtain ⟨U,hU,hb,_⟩ := (round Z hd hz hu hv hr ht hs he).mp hg
  have ha := endpoint Z.valid Z.widths hf
  change R p x i - L p x i = -s at hj
  exact ⟨U,hU,read_jump Z.valid hx (by linarith)⟩

theorem short (Z : Floor W p x z d P) (hd : 0 < d) (hz : 0 ≤ ∑ l, z l)
    (hx : Independent x) (hI : End p i B C) (hs : 0 < spanLen C x)
    (hl : spanLen C x ≤ x i) (hu : u ∈ Ico 0 (spanLen C x)) (hv : v ∈ Ico 0 (x i))
    (hr : Here p z i r) (ht : Here p z i t)
    (hf : follows p x V (R p x i + u) (L p x i + v))
    (he : W.V.move K (cell P p x z i u r) = cell P p x z i v t)
    (hg : cell P p x z i u r ∈ seek W (-spanLen C x) K) :
    ∃ j ∈ C, V = [j] := by
  have hu' : u ∈ Ico 0 (x i) := ⟨hu.1,hu.2.trans_le hl⟩
  obtain ⟨U,_,h⟩ := dominant Z hd hz hx (hI.jump x) hu' hv hr ht hs.le hf he hg
  have hh : ∀ j, 0 ≤ height p (vector V) j := h ▸ counts_nn U
  cases V with
  | nil =>
    change R p x i + u = L p x i + v at hf
    have hj : R p x i - L p x i = -spanLen C x := hI.jump _
    linarith only [hf,hj,hu.2,hv.1]
  | cons j V =>
    obtain ⟨hj,rfl⟩ := Arc.one hI Z.widths hs hl (le_add_of_nonneg_right hu.1) hf hh
    exact ⟨j,hj,rfl⟩

end Riding

end Defect

end PMix.Fixed
