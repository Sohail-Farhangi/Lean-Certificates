module

public import PCoeff.PlumeUniform

/-! # Summing over the dyadic index functions -/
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

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}

namespace Plume
open Cavity
variable {D : ProbeSpace k}

variable {f g : Fin k → ℕ} {N₀ : ℕ}

namespace Plan
variable (P : Plan k)

def slot (p : Rows (Fin k)) (t : ℝ) (n : ℕ) (u : Tags k n) :=
  {a ∈ P.panel p t (fun m ↦ u.1 m) (fun m ↦ u.2 m) |
    P.fits (fun m ↦ u.1 m) (fun m ↦ u.2 m) n ∧ (u.2 P.pivot).val = 0}

def pack (p : Rows (Fin k)) (t : ℝ) (n : ℕ) :=
  ⋃ v : Tags k n, P.slot p t n v

theorem slot_bound (hp : p.Valid) (ho : (interior (cone p)).Nonempty)
    (ht : 0 < t) (hu : t ≤ 1) (n : ℕ) (u : Tags k n) :
    volume (P.slot p t n u) ≤ ENNReal.ofReal ((256:ℝ)^k*(1/2:ℝ)^n) := by
  by_cases he : (P.slot p t n u).Nonempty
  · obtain ⟨a,_,hn,hg⟩ := he
    exact le_trans (measure_mono (fun _ h ↦ h.1)) (P.bounded hp ho ht hu hn hg)
  rw [Set.not_nonempty_iff_eq_empty.mp he,measure_empty]
  exact bot_le

theorem pack_bound (hp : p.Valid) (ho : (interior (cone p)).Nonempty)
    (ht : 0 < t) (hu : t ≤ 1) (n : ℕ) :
    volume (P.pack p t n) ≤ ENNReal.ofReal (cost k n) := by
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum (P.slot_bound hp ho ht hu n)).trans_eq ?_)
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  rfl

end Plan

end Plume

end Strand

end Hinge

end Prism
end PMix.Fixed
