module

public import PCoeff.TrailStretch

/-! # Uniform volume factor for the horizontal and vertical substitution -/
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


def inflate (i j w : Fin k) (a u : ℝ) := (stretch j w a u).prodMap (pinch i w (u/a))

theorem inflate_det (L : Fan p i j w) (hk : 2 ≤ k) (ha : 0 < a) (u : ℝ) :
    LinearMap.det (inflate i j w a u) = 2 * u^(k-1) := by
  have hn : Finset.univ.filter (fun m ↦ m ∉ ({i,w} : Finset (Fin k))) =
      ({i,w} : Finset (Fin k))ᶜ := by ext; simp
  rw [inflate,LinearMap.det_prodMap,stretch_det L.apart.2,pinch,LinearMap.det_toLin',
    Matrix.det_diagonal]
  simp only [factors]
  rw [← Finset.prod_filter,Finset.prod_const,hn,Finset.card_compl,Fintype.card_fin,
    Finset.card_pair L.ne,mul_assoc,← mul_pow,mul_div_cancel₀ _ ha.ne',
    mul_assoc,← pow_succ',show k-2+1=k-1 by omega]

theorem inflate_volume (L : Fan p i j w) (hk : 2 ≤ k) (ha : 0 < a) (hu : 0 < u)
    (E : Set ((Fin k → ℝ) × (Fin k → ℝ))) :
    volume (inflate i j w a u '' E) = ENNReal.ofReal (2*u^(k-1)) * volume E := by
  have : MeasurableAdd (Fin k → ℝ) := ⟨fun x ↦ by fun_prop, fun x ↦ by fun_prop⟩
  have : (volume : Measure ((Fin k → ℝ) × (Fin k → ℝ))).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure _ _
  rw [Measure.addHaar_image_linearMap,inflate_det L hk ha,abs_of_pos (by positivity)]

end Strand

end Hinge

end Prism
end PMix.Fixed
