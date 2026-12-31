module

public import PCoeff.TrailSeries
public import PCoeff.TrailGain

/-! # Counting sectors by the largest dyadic index -/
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
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}

variable {S : Finset (Fin k)}

variable {f : Fin k → ℕ} {N₀ : ℕ}


def tagged (p : Rows (Fin k)) (R : ℝ) (n : ℕ) (g : Labels k n) :=
  {a ∈ sector p R (fun i ↦ g i) |
    (∃ j, (g j).val = 0) ∧ (n = 0 ∨ ∃ i, k*n < (g i).val)}

def heap (p : Rows (Fin k)) (R : ℝ) (n : ℕ) :=
  ⋃ g : Labels k n, tagged p R n g

theorem tagged_bound (hp : p.Valid) (ho : (interior (cone p)).Nonempty)
    (hr : 0 ≤ R) (n : ℕ) (g : Labels k n) :
    volume (tagged p R n g) ≤ ENNReal.ofReal ((8*R)^k*(1/2:ℝ)^n) := by
  by_cases he : (tagged p R n g).Nonempty
  · obtain ⟨a,_,⟨j,hj⟩,hn⟩ := he
    refine (measure_mono (show tagged p R n g ⊆ sector p R (fun i ↦ g i) from
      fun _ h ↦ h.1)).trans ?_
    rcases hn with rfl|⟨i,hi⟩
    · simpa using sector_general hr p (fun i ↦ (g i).val)
    exact sector_gain hp ho hr (i:=i) (j:=j) hi hj
  rw [Set.not_nonempty_iff_eq_empty.mp he,measure_empty]
  exact bot_le

theorem heap_bound (hp : p.Valid) (ho : (interior (cone p)).Nonempty)
    (hr : 0 ≤ R) (n : ℕ) :
    volume (heap p R n) ≤ ENNReal.ofReal (countCost k R n) := by
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum (tagged_bound hp ho hr n)).trans_eq ?_)
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  rfl

end Strand

end Hinge

end Prism
end PMix.Fixed
