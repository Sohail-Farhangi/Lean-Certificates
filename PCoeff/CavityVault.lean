module

public import PCoeff.CavityBound

/-! # A finite-volume envelope, including chambers with arbitrarily small widths -/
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
open Mosaic PMix.Fixed.Prism.Hinge.Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

namespace Cavity
variable {f g : Fin k → ℕ} {N₀ : ℕ}


def slot (p : Rows (Fin k)) (i : Fin k) (n : ℕ) (u : Tags k n) :=
  {a ∈ sector p i (fun m ↦ u.1 m) (fun m ↦ u.2 m) |
    legal p i (fun m ↦ u.1 m) (fun m ↦ u.2 m) n}

def pack (p : Rows (Fin k)) (i : Fin k) (n : ℕ) :=
  ⋃ u : Tags k n, slot p i n u

def vault (p : Rows (Fin k)) (i : Fin k) := ⋃ n, pack p i n

theorem slot_bound (hp : p.Valid) (ho : (interior (cone p)).Nonempty)
    (i : Fin k) (n : ℕ) (u : Tags k n) :
    volume (slot p i n u) ≤ ENNReal.ofReal ((256:ℝ)^k*(1/2:ℝ)^n) := by
  by_cases he : (slot p i n u).Nonempty
  · obtain ⟨a,_,hn⟩ := he
    exact le_trans (measure_mono (fun _ h ↦ h.1)) (bounded hp ho hn)
  rw [Set.not_nonempty_iff_eq_empty.mp he,measure_empty]
  exact bot_le

theorem pack_bound (hp : p.Valid) (ho : (interior (cone p)).Nonempty)
    (i : Fin k) (n : ℕ) : volume (pack p i n) ≤ ENNReal.ofReal (cost k n) := by
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum (slot_bound hp ho i n)).trans_eq ?_)
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  rfl

theorem vault_finite (hp : p.Valid) (ho : (interior (cone p)).Nonempty) (i : Fin k) :
    volume (vault p i) < ∞ := by
  refine lt_of_le_of_lt ((measure_iUnion_le _).trans
    (ENNReal.tsum_le_tsum (pack_bound hp ho i))) ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by unfold cost; positivity) (converges k)]
  exact ENNReal.ofReal_lt_top

end Cavity

end Strand

end Hinge

end Prism
end PMix.Fixed
