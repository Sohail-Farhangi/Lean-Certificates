module

public import PCoeff.SplitFades
public import PCoeff.EdgeCost

/-! # A linear bound on the length of every contributing itinerary -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Return
open PMix.Rauzy Pressure Matrix Finset Real
open scoped Matrix
variable {k N n m : ℕ} {r p : Rows (Fin k)} {A J l v : List (Arrow (Fin k))}

variable (C : Cut r A J)

open Radial Radial.Upper PMix.SectionMap
variable {x y z : Space k}

open PMix.Tree PMix.Tree.Branches
variable {a δ c : ℝ}

variable (M : Margin r A J a)

open Suspend PMix.Marker
variable (hs : Standard r) (hc : Clean (A++J))

open PMix.Fixed.Clock
variable {d : ℝ}

open Edge PMix.Fixed.Clock.Score
variable {B u b : ℝ} {f : Space k} {w : Block r A J n}

open PMix.Fixed.Order
variable {g : Gaps r A J} {H : Block r A J 1} {i j : Fin k}

variable (hb : Bent r) (hw : Swept r A)


def depth (A : List (Arrow (Fin k))) (H : Block r A J 1) :=
  ⌈Speed.length A * Speed.length (spell H)⌉₊

theorem cost_floor (h : ∀ i, b ≤ z i) (w : List (Fin k)) :
    b * w.length ≤ Edge.cost z w := by
  induction w with
  | nil => simp [Edge.cost,vector,dotProduct,Rauzy.visits]
  | cons i w ih =>
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,mul_add,mul_one,
      show i::w = [i]++w from rfl,Edge.cost_add,cost_one,add_comm]
    exact add_le_add (h _) ih

include C hs in
theorem short_words (hf : Short H f) : ∀ w ∈ eligible r f, w.length ≤ depth A H := by
  intro w hw
  have : NeZero k := C.ne
  obtain ⟨y,hy⟩ := source_exists C hs
  have hh := cost_floor (source_floor C hs hy) w
  rw [Edge.cost,roof_eq hs.1 hw.2] at hh
  have hi := source_base C hs hy
  have he := scale_height (C.loop H) hs.1 hi.1 0
  rw [hi.2,mul_one] at he
  have hb := (inv_mul_le_iff₀ (Speed.length_pos A)).mp
    (hh.trans ((hf y hy 0).le.trans he))
  exact_mod_cast hb.trans (Nat.le_ceil _)

end Return

end PMix.Fixed
