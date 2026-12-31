module

public import PCoeff.CordCaps

/-! # Lower estimates under solitude only -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic PMix.Fixed.Prism.Hinge.Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

namespace Cord
variable {g h m n : Fin k} {D E W A₁ A₂ : List (Fin k)}
variable {d₀ d₁ : Fin k → Fin k → Prop}

open Defect.Riding Defect.Riding.Ports


open Defect PMix.Zip

theorem lower_bound (hs : Solitary p) (T : End p w B C) (hj : j ∈ C)
    (hh : Barrier.Bot p z w j C a) :
    R p z w + z w ≤ a ∧ -height p z w ≤ a := by
  have hv := shallow hs T (by rintro rfl; simp at hj) hh
  rw [Barrier.Bot,ite_eq_left hv] at hh
  obtain ⟨U,hU,he⟩ := hh
  have hb := (bottom hs T hU he).first (Ne.symm (distinct T hj))
  constructor <;> linarith only [hv,hb]

theorem lower_trace (hs : Solitary p) (T : End p w B C) (hj : j ∈ C)
    (hh : Barrier.Bot p z w j C a)
    (hl : right p w m < right p j m) (hne : m ≠ w) : R p z m ≤ a := by
  have hv := shallow hs T (by rintro rfl; simp at hj) hh
  rw [Barrier.Bot,ite_eq_left hv] at hh
  obtain ⟨U,hU,he⟩ := hh
  have hb := (bottom hs T hU he).inside hl hne
  unfold R at *
  linarith only [hb]

end Cord

end Strand

end Hinge

end Prism
end PMix.Fixed
