module

public import PCoeff.PrismNet

/-! # The star for a completely reversing order -/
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

namespace Pairs

variable {e : Arrow (Fin k)}

def spoke (i : Fin k) : V k := point none + point (some i)

theorem spoke_read (i : Fin k) (x : V k) : spoke i ⬝ᵥ x = x none + x (some i) := by
  rw [dotProduct_comm,spoke,dotProduct_add,read,read]

def Star (p : Rows (Fin k)) := ∀ i j, form p i j = if i = j then 0 else if i < j then 1 else -1

def starNet (hs : Star p) : Net p where
  wire := spoke
  links i := ⟨none,some i,rfl⟩
  lift x := by
    let y : V k := fun a ↦ a.elim 0 x
    exact ⟨y,fun i ↦ by rw [spoke_read];simp [y]⟩
  vanish y hy := by
    have hv (a : Option (Fin k)) : y none = y a := by
      cases a with
      | none => rfl
      | some i =>
        have he := hy i
        rw [spoke_read] at he
        exact add_right_cancel (he.trans (cancel_bit _).symm)
    intro a b
    exact (hv a).symm.trans (hv b)
  metric i j := by
    rw [hs,spoke_read]
    by_cases he : i = j
    · subst j
      simpa [spoke,point,cancel_bit] using Reads.zero
    rw [ite_eq_right he]
    split
    · simpa [spoke,point,he] using Reads.one
    simpa [spoke,point,he] using Reads.minus

end Pairs
end Prism
end PMix.Fixed
