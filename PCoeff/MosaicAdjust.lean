module

public import PCoeff.MosaicLedger

/-! # The exact relation between the running balance and the full loss -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z v τ : Fin k → ℝ} {a b t s d c : ℝ} {i j w : Fin k}
  {A B U V L : List (Fin k)} {m n : ℕ}

variable {G F : Set ℝ}


def correction (p : Rows (Fin k)) (w : Fin k) (x v : Fin k → ℝ) (d : ℝ) (i : Fin k) :=
  mass (lost p x v d) (tip p.top x i) - mass (lost p x v d) (gate p w x d) +
    fault p x v d i

theorem adjust (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (w : Fin k) (z v : Fin k → ℝ) (d : ℝ) (L : List (Fin k)) :
    ledger p w x z v d L =
      (height p z ⬝ᵥ x - value p x z v (-d)) +
        ∑ i ∈ L.toFinset, correction p w x v d i * z i := by
  rw [← bill_nil hp hx w,ledger]
  have he : bill p w x z v d L - bill p w x z v d [] =
      ∑ i ∈ L.toFinset, (mass (lost p x v d) (tip p.top x i) -
        mass (lost p x v d) (gate p w x d)) * z i := by
    rw [bill,bill,dotProduct,dotProduct,← Finset.sum_sub_distrib,
      ← Finset.sum_filter_of_ne (s := Finset.univ) (p := fun i ↦ i ∈ L)]
    · rw [show Finset.univ.filter (fun i ↦ i ∈ L) = L.toFinset by ext; simp]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [debt,List.mem_toFinset.mp hi,ite_true,List.not_mem_nil,ite_false]
      ring
    · intro i _ hne
      by_contra hi
      simp [debt,hi] at hne
  simp only [correction,add_mul,Finset.sum_add_distrib]
  rw [← he]; ring

end Mosaic

end PMix.Fixed
