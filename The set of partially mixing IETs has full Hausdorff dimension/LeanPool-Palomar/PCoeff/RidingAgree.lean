module

public import PCoeff.RidingProfile

/-! # An agreement test independent of the entry path -/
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


theorem agree (Z : Floor W p x z d P) (hd : 0 < d) (hz : 0 ≤ ∑ l, z l)
    (hx : Independent x) (hs : 0 ≤ s) (hj : p.jump x i = -s)
    (hu : u ∈ Ico 0 (x i)) (hv : v ∈ Ico 0 (x j))
    (hr : Here p z i r) (ht : Here p z j t)
    (hf : follows p x V (R p x i + u) (L p x j + v))
    (he : t = (L p z i+r) - Edge.cost (height p z) V - L p z j) :
    cell P p x z i u r ∈ seek W (-s) (height p z i) ↔
      ∃ U, Sail p z j t U i ∧ vector U = profile p i j V := by
  have ha := endpoint Z.valid Z.widths hf
  change R p x i - L p x i = -s at hj
  have hb := profile_apply Z.valid i j V x
  rw [round Z hd hz hu hv hr ht hs (lift Z hu hf he)]
  constructor
  · rintro ⟨U,hU,hv',_⟩
    refine ⟨U,hU,read_grid hx (vector_grid _) (profile_grid ..) ?_⟩
    rw [← span_vector]
    linarith only [ha,hj,hb,hv']
  rintro ⟨U,hU,hu'⟩
  refine ⟨U,hU,?_,?_⟩
  · rw [span_vector,hu']
    linarith only [ha,hj,hb]
  rw [span_vector,hu',profile_time Z.valid]
  linarith only [he]

end Riding

end Defect

end PMix.Fixed
