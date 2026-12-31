module

public import PCoeff.AxisWeak

/-! # Endpoint conventions for weak ranks -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed





namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}


namespace Relay
variable {j o h : ℕ} {g v : Fin k → ℝ} {e : ℝ}


namespace Loft
variable {α β : ℝ} {M N : ℕ}

open Prism.Hinge.Strand Matrix
variable {P W : List (Fin k)}

namespace PrismPair
variable {L J : ℝ}


def Foreign (T : ℝ → ℝ) (n : ℕ) (a t : ℝ) :=
  ∀ i < n, T^[i+1] a ≠ t

theorem weak_away (he : T^[n] a = b) (ht : Foreign T n a t) :
    weak T n a t = rank T n a t + probe t b - probe t a := by
  have hh := weak_diff T n a t
  rw [Finset.sum_eq_zero (fun i hi ↦ ite_eq_right (ht i (Finset.mem_range.mp hi))),
    arrivals he,coreRank] at hh
  linarith only [hh]

theorem weak_self (hi : Function.Injective (fun i : ℕ ↦ T^[i] a))
    (he : T^[n] a = b) (hn : 0 < n) :
    weak T n a b = rank T n (T a) b + 1 := by
  have hh := weak_diff T n a b
  rw [Finset.sum_eq_single (n-1)] at hh
  · rw [Nat.sub_add_cancel hn,he,ite_eq_left rfl] at hh
    linarith only [hh]
  · intro i _ hi'
    exact ite_eq_right fun h ↦ hi' (by
      have h' : i+1=n := hi (h.trans he.symm)
      omega)
  exact fun h ↦ (h (Finset.mem_range.mpr (by omega))).elim

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
