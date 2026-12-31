module

public import PCoeff.TourInverse
public import PCoeff.TourAlter

/-! # The uniform flag change of a full run -/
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


variable {n : ℕ}

theorem Axis.inv_top (h : Axis p a b A B) (hl : growsAt p b (B++[a]) n l)
    (x : Fin k → ℝ) :
    (∀ i, i ≠ a → Suspend.up p (undo l x) i = Suspend.up p x i) ∧
    (∀ i, i ≠ b → dn p (undo l x) i = dn p x i + n * Suspend.up p x b) := by
  have hn := h.1.2.1
  rw [h.2.2.2] at hn
  rw [hl.inv (List.nodup_cons.mp hn).1,h.upper]
  constructor
  · intro i hi
    rw [h.alter (fun j _ hj ↦ by simp [atom,hj]) hi]
    simp [atom,h.2.1]
  intro i hi
  rw [h.alter' (fun j _ hj ↦ by simp [atom,hj]) hi]
  simp [atom]

theorem Axis.inv_bot (h : Axis p a b A B) (hl : growsAt p a (A++[b]) 1 l)
    (x : Fin k → ℝ) :
    (∀ i, i ≠ a → Suspend.up p (undo l x) i = Suspend.up p x i + dn p x a) ∧
    (∀ i, i ≠ b → dn p (undo l x) i = dn p x i) := by
  have hn := h.1.1
  rw [h.2.2.1] at hn
  rw [hl.inv (List.nodup_cons.mp hn).1,h.lower]
  constructor
  · intro i hi
    rw [h.alter (fun j hj _ ↦ by simp [atom,hj]) hi]
    simp [atom]
  intro i hi
  rw [h.alter' (fun j hj _ ↦ by simp [atom,hj]) hi]
  simp [atom,h.2.1.symm]

end Order

end PMix.Fixed
