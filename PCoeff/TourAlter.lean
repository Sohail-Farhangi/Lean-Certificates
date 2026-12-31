module

public import PCoeff.TourEnds

/-! # The effect on flags of changing only the two extreme labels -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Order
open PMix.Rauzy
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l : List (Arrow (Fin k))} {x : Fin k → ℝ} {u : ℝ} {a b i : Fin k}
  {A B V W : List (Fin k)}

open Matrix Finset
open scoped Matrix
variable {j : Fin k} {v : List (Arrow (Fin k))}

open PMix.Fixed.Suspend
variable {s : Side} {y z : Fin k → ℝ}


theorem Axis.alter (h : Axis p a b A B) (hz : ∀ j, j ≠ a → j ≠ b → z j = 0)
    (hi : i ≠ a) : Suspend.up p (x+z) i = Suspend.up p x i + z a := by
  have hn := h.1.1
  have hm := (h.1.2.2 i).1
  rw [h.2.2.1] at hn hm
  rw [Suspend.up,Suspend.up,position_add,h.2.2.1,off_head hn hm hi hz]

theorem Axis.alter' (h : Axis p a b A B) (hz : ∀ j, j ≠ a → j ≠ b → z j = 0)
    (hi : i ≠ b) : dn p (x+z) i = dn p x i - z b := by
  have he := h.flip.alter (x:=x) (z:=z) (fun j h₁ h₂ ↦ hz j h₂ h₁) hi
  simp only [Suspend.up] at he
  rw [dn,dn,he]; ring

theorem Axis.wide (h : Axis p a b A B) (hl : growsAt p b (B++[a]) 1 l)
    (hx : ∀ i, 0 < x i) :
    Suspend.up p (product ℝ l *ᵥ x) b < (product ℝ l *ᵥ x) b := by
  rw [hl.2,Nat.cast_one,one_mul,h.alter (fun j _ hj ↦ by simp [atom,hj]) h.2.1.symm,h.upper]
  simpa [atom,h.2.1] using hx b

end Order

end PMix.Fixed
