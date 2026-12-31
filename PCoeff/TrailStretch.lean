module

public import PCoeff.TrailCover
public import PCoeff.HingeBand

/-! # Anisotropic scaling in a slit window -/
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


def ratios (j w : Fin k) (a u : ℝ) (m : Fin k) :=
  if m = w then 2 else if m = j then u else a

def stretch (j w : Fin k) (a u : ℝ) := Matrix.toLin' (diagonal (ratios j w a u))

theorem stretch_at (j w : Fin k) (a u : ℝ) (x : Fin k → ℝ) (m : Fin k) :
    stretch j w a u x m = ratios j w a u m * x m := by
  rw [stretch,Matrix.toLin'_apply,Matrix.mulVec_diagonal]

theorem stretch_det (h : w ≠ j) (a u : ℝ) :
    LinearMap.det (stretch j w a u) = 2 * u * a^(k-2) := by
  have he (m : Fin k) : ratios j w a u m =
      (if m = w then 2 else 1) * (if m = j then u else 1) *
      (if m ∉ ({w,j} : Finset (Fin k)) then a else 1) := by
    unfold ratios
    split_ifs <;> simp_all
  have hn : Finset.univ.filter (fun m ↦ m ∉ ({w,j} : Finset (Fin k))) =
      ({w,j} : Finset (Fin k))ᶜ := by ext; simp
  rw [stretch,LinearMap.det_toLin',Matrix.det_diagonal]
  simp_rw [he]
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_ite_eq',
    Finset.prod_ite_eq',← Finset.prod_filter,Finset.prod_const,hn,Finset.card_compl,
    Fintype.card_fin,Finset.card_pair h]
  simp

end Strand

end Hinge

end Prism
end PMix.Fixed
