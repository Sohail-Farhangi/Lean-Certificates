module

public import PCoeff.IncidenceOverall

/-! # A large fixed-scale sample somewhere inside the parameter interval -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Incidence
open Metric Radial
open scoped Classical
variable {k : ℕ} {x y z v w : Space k} {f g : Space k →L[ℝ] ℝ}
  {a b c d r s t u C D K L M R S U V ε : ℝ}
  {μ ν : Measure (Space k)} {E F X Y : Set (Space k)}

variable {B : Kernel k}

variable {i j m n : ℕ}

variable {P G H : Kernel k} {δ : ℝ}


variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem large_sample (H : Kernel k) (hx : Cloud μ X D ε R) (hy : Cloud ν Y D ε R)
    (hC : 0 < C) (hr : 0 < r) (he : r/(2*C) ≤ δ)
    (hp : interiorBand P G X Y a b δ C)
    (hL : volume.real (Icc a b) * L < (μ.prod ν).real univ * (1/(2*C))) :
    ∃ s ∈ Icc a b, L < mass μ ν (pencil P G H s 0) r := by
  by_contra! hn
  have hi : IntegrableOn (fun s ↦ mass μ ν (pencil P G H s 0) r) (Icc a b) :=
    (joint_int P G H a b hr).integral_prod_left
  have ht := setIntegral_mono_on hi (integrableOn_const (by simp)) measurableSet_Icc hn
  rw [setIntegral_const,smul_eq_mul] at ht
  exact hL.not_ge ((overall H hx hy hC hr he hp).trans ht)

end Incidence

end PMix.Fixed
