module
public import Revision.XIPinch

/-! The new mass, the new weight, and the inherited boundary conditions. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I : Type} {i j : I} {f g : R} {w m : I → ℕ} {p q : M I}

variable [DecidableEq I]
def joined (m : I → ℕ) (i : I) (b : Rest i) (k : ℕ) (l : Rest i) :=
  m l.val + if l = b then m i + k else 0

theorem joined_main (m : I → ℕ) (b : Rest i) (k : ℕ) :
    joined m i b k b = m b.val + (m i + k) := by simp [joined]

theorem joined_else (m : I → ℕ) {b l : Rest i} (h : l ≠ b) (k : ℕ) :
    joined m i b k l = m l.val := by simp [joined,h]

theorem joined_zero {b l : Rest i} {k : ℕ} (h : joined w i b k l = 0) :
    w l.val = 0 := (Nat.add_eq_zero_iff.mp h).1

theorem no_one {b : Rest i} {k : ℕ} (h : Regular g w m (wall i b.val ^ k * p))
    (he : joined w i b k b = 1) : wall i b.val ∣ p := by
  rw [joined_main] at he
  have h1 := h.weight i
  have h2 := h.weight b.val
  have hk : k = 1 := by omega
  subst k
  rw [pow_one] at h
  exact first_order h (Ne.symm b.property) (by omega) (by omega)

theorem joined_boundary {b : Rest i} {k : ℕ} (hg : g ≠ 0)
    (h : Regular g w m (wall i b.val ^ k * p)) {l} (hl : joined w i b k l = 0) :
    atX l g ∣ meetAt i b p := by
  have he := map_dvd (meetAt i b)
    (boundary_after (Ne.symm b.property) l.val hg (h.boundary _ (joined_zero hl)))
  rwa [meet_atX,pinch_val] at he


end Katznelson.Substitutions
end
