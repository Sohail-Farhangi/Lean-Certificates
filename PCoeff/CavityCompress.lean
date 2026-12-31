module

public import PCoeff.TrailStretch

/-! # Compress every width but one -/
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


def compress (i : Fin k) (a : ℝ) :=
  (stretch i i a a).prodMap (LinearMap.id : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ))

theorem compress_det (i : Fin k) (a : ℝ) :
    LinearMap.det (compress i a) = 2*a^(k-1) := by
  have he (m : Fin k) : ratios i i a a m =
      (if m = i then 2 else 1) * (if m ∉ ({i} : Finset (Fin k)) then a else 1) := by
    unfold ratios
    split_ifs <;> simp_all
  have hn : Finset.univ.filter (fun m ↦ m ∉ ({i} : Finset (Fin k))) =
      ({i} : Finset (Fin k))ᶜ := by ext; simp
  rw [compress,LinearMap.det_prodMap,LinearMap.det_id,mul_one,stretch,LinearMap.det_toLin',
    Matrix.det_diagonal]
  simp_rw [he]
  rw [Finset.prod_mul_distrib,Finset.prod_ite_eq',← Finset.prod_filter,Finset.prod_const,
    hn,Finset.card_compl,Fintype.card_fin,Finset.card_singleton]
  simp

theorem compress_volume (i : Fin k) (ha : 0 < a)
    (E : Set ((Fin k → ℝ) × (Fin k → ℝ))) :
    volume (compress i a '' E) = ENNReal.ofReal (2*a^(k-1)) * volume E := by
  have : MeasurableAdd (Fin k → ℝ) := ⟨fun x ↦ by fun_prop, fun x ↦ by fun_prop⟩
  have : (volume : Measure ((Fin k → ℝ) × (Fin k → ℝ))).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure _ _
  rw [Measure.addHaar_image_linearMap,compress_det,abs_of_pos (by positivity)]

end Cavity

end Strand

end Hinge

end Prism
end PMix.Fixed
