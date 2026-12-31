module

public import PCoeff.GleamEarly

/-! # Cost of all fan windows at or below the logarithmic threshold -/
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

open Dock Return PMix.Marker
variable {δ : ℝ} {Y₀ : ℝ → Set (Joint k)}


def shortScale (u : ℝ) := 4 * u * (size u)^3

def tiny (p : Rows (Fin k)) (i j w : Fin k) (u : ℝ) :=
  {y ∈ globe p i j w u | y.1 i ≤ shortScale u * y.1 w}

theorem tiny_cover (L : Fan p i j w) (hk : 3 ≤ k) (ho : (interior (cone p)).Nonempty)
    (hu : u ∈ Ioo (0:ℝ) 1) (he : earlyScale u ∈ Ioo (0:ℝ) 1) :
    tiny p i j w u ⊆ ⋃ m ∈ Finset.range (earlySteps u), basin p i j w (point u m) u := by
  intro y hy
  have hs := (globe_ends L hk ho hu.1 hy.1).1
  have hw : y.1 w ≤ 2 := hy.1.2.2.2
  have hh : y.1 i < point u (earlySteps u) := by
    apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_left (early_max he) hu.1)
    have hp : 0 ≤ shortScale u := mul_nonneg (mul_nonneg (by norm_num) hu.1.le) (pow_nonneg (steps_pos hu).le _)
    exact (hy.2.trans (mul_le_mul_of_nonneg_left hw hp)).trans_eq (by unfold shortScale; ring)
  obtain ⟨m,_,hm⟩ := point_first hu hs.1 hs.2
  have hl : m < earlySteps u := by
    by_contra! hn
    exact hh.not_ge ((mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) hn) hu.1.le).trans hm.1.le)
  exact mem_iUnion₂.mpr ⟨m,Finset.mem_range.mpr hl,
    (globe_crop L hk ho hu.1 (point u m) ⟨hy.1,hm⟩).1⟩

theorem tiny_bound (L : Fan p i j w) (hk : 3 ≤ k) (ho : (interior (cone p)).Nonempty)
    (hu : u ∈ Ioo (0:ℝ) 1) (he : earlyScale u ∈ Ioo (0:ℝ) 1) :
    volume (tiny p i j w u) ≤ ENNReal.ofReal
      ((earlySteps u:ℝ) * (2*u^(k-1)*volume.real (bowl p))) := by
  refine (measure_mono (tiny_cover L hk ho hu he)).trans ((measure_biUnion_finset_le ..).trans ?_)
  have hh := Finset.sum_le_sum (s:=Finset.range (earlySteps u))
    (fun m _ ↦ basin_bound L (by omega) (show 0 < point u m from mul_pos hu.1
      (by positivity)) hu.1)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hh
  refine hh.trans_eq ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg (earlySteps u)),ENNReal.ofReal_natCast,
    ENNReal.ofReal_mul (show 0 ≤ 2*u^(k-1) by have := hu.1; positivity),measureReal_def,
    ENNReal.ofReal_toReal (bowl_finite L.valid ho).ne]

end Strand

end Hinge

end Prism
end PMix.Fixed
