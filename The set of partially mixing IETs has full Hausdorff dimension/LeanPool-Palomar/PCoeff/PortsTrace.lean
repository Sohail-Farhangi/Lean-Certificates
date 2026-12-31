module

public import PCoeff.PortsAfter

/-! # Upper flags along a straight chain -/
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

namespace Ports
open Prism
variable {l h : Fin k}


theorem trace_top (hp : p.Valid) (hf : Faithful p)
    (hs : Sail p z i r U j) (ht : Terminal p.top j)
    (hu : vector U = left p j - left p i)
    (hl : left p i l < left p j l) (hne : l ≠ i) :
    L p z i + r < L p z l := by
  induction hs with
  | stay => exact (lt_irrefl _ hl).elim
  | @step i n j r U hn hs ih =>
    obtain ⟨hr,ha,hv⟩ := after_top hp hf ht hn hs hu
    have he : L p z n = L p z i + z i := ha z
    by_cases h : l = n
    · rw [h,he]
      linarith only [hr]
    have hl' : left p n l < left p j l := by
      have h' : left p n = left p i + point i := step_row ha
      rw [h',Pi.add_apply,point,Pi.single_eq_of_ne hne,add_zero]
      exact hl
    have hh := ih ht hv hl' h
    linarith only [hh,he]

theorem after_rank (hp : p.Valid) (hx : ∀ l, 0 < x l)
    (h : L p x i < L p x l) (hh : L p x l < L p x j) : left p i l < left p j l := by
  unfold L at h hh
  have hr := Barrier.prior_check hp.1 (fun a ↦ (hp.2.2 a).1) hx
  rw [left,left,hr,hr,ite_eq_right h.not_gt,ite_eq_left hh]
  exact zero_lt_one

end Ports

end Riding

end Defect

end PMix.Fixed
