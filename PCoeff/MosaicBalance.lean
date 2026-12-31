module

public import PCoeff.MosaicReady
public import PCoeff.MosaicFaultValue

/-! # The initial balance is the bilinear mixed-label loss -/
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

variable {o : Fin k}


theorem Rail.bill_zero (h : Rail p w) (ht : p.top = L++[w])
    (hx : ∀ i, 0 < x i) (hm : 0 < m)
    (hd : d = m * period p w x) (hD : d ≤ x w) (z : Fin k → ℝ) :
    bill p w x z (laps w m) d L = 0 := by
  have he : debt p w x (laps w m) d L = 0 := by
    funext i
    have hb : d ≤ tip p.bottom x i := by
      unfold tip
      by_cases hi : i = w
      · rw [hi,h.start_eq,zero_add]; exact hD
      exact (hD.trans (h.bottom_le hx hi)).trans (le_add_of_nonneg_right (hx i).le)
    rw [debt,h.full_loss hx hm hd hb (tip_le h.ok.2.1 (fun j ↦ (h.ok.2.2 j).2) hx _)]
    split
    · rw [h.gate_loss hx hm hd hD,sub_self]; rfl
    next hi =>
      rw [h.prefix ht,not_ne_iff] at hi
      subst i
      have ha : d ≤ tip p.top x w :=
        hD.trans (le_add_of_nonneg_left (position_nonneg _ _ hx))
      rw [h.full_loss hx hm hd ha (tip_le h.ok.1 (fun j ↦ (h.ok.2.2 j).1) hx _),sub_self]
      rfl
  rw [bill,he,zero_dotProduct]

def penalty (p : Rows (Fin k)) (o w : Fin k) (x z : Fin k → ℝ) :=
  ∑ i, if i ≠ w then mismatch p o w x i * z i else 0

theorem balance (h : Axis p o w A B) (ht : p.top = L++[w])
    (hx : ∀ i, 0 < x i) (hm : 0 < m)
    (hd : d = m * period p w x) (hD : d ≤ x w) (z : Fin k → ℝ) :
    ledger p w x z (laps w m) d L = m * penalty p o w x z := by
  have hr := rail_of h
  have he : L.toFinset = Finset.univ.filter (fun i ↦ i ≠ w) := by
    ext i
    simp [hr.prefix ht i]
  rw [ledger,hr.bill_zero ht hx hm hd hD,zero_add,he,penalty,← Finset.sum_filter,
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i hi ↦ ?_)
  rw [fault_value h hx (Finset.mem_filter.mp hi).2 hd hD,mul_assoc]

end Mosaic

end PMix.Fixed
