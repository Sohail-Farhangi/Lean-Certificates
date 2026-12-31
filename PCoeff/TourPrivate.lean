module

public import PCoeff.TourForce
public import PCoeff.TourDiff
public import PCoeff.TourAlter

/-! # All nontrivial differences of endpoints can be made distinct -/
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


def privateWidth (p : Rows (Fin k)) (b : Fin k) (x : Fin k → ℝ) :=
  Suspend.up p x b < x b ∧ ∀ i j a c, i ≠ j →
    Suspend.up p x i - Suspend.up p x j = Suspend.up p x a - Suspend.up p x c → i = a ∧ j = c

theorem Axis.private_loop (h : Axis p a b A B) :
    ∃ l, Walk p l p ∧ ∀ x : Fin k → ℝ, (∀ i, 0 < x i) → privateWidth p b (product ℝ l *ᵥ x) := by
  classical
  let f := fun t : Fin k × Fin k × Fin k × Fin k ↦
    diff p t.1 t.2.1 - diff p t.2.2.1 t.2.2.2
  let S := (Finset.univ.image f).erase 0
  obtain ⟨l,hl⟩ := h.top_power 1
  obtain ⟨v,hv,he⟩ := h.force_all S (fun _ h ↦ (Finset.mem_erase.mp h).1) hl.1
  refine ⟨_,hl.1.append hv,fun x hx ↦ ⟨?_,?_⟩⟩
  · rw [product_append,← mulVec_mulVec]
    exact h.wide hl (hv.product_pos hx)
  intro i j i' j' hi hh
  apply diff_eq h.1 hi
  by_contra hne
  have ht : f (i,j,i',j') ∈ S :=
    Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hne,Finset.mem_image_of_mem f (Finset.mem_univ _)⟩
  exact he _ ht x hx (sub_eq_zero.mpr hh)

end Order

end PMix.Fixed
