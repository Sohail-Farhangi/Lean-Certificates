module

public import PCoeff.AxisPick

/-! # The two exponents in a logarithmic slice -/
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


namespace Axis
open Real
variable {η K : ℝ} {m n : ℕ} {a₁ t₁ : ℝ → ℝ}


def Rate (f : ℝ → ℝ) (c : ℝ) :=
  (∀ u, 0 < u → 0 < f u) ∧
    Tendsto (fun u ↦ log (f u) / size u) (𝓝[>] 0) (𝓝 c)

theorem width_rate (hη : 0 ≤ η) : Rate (width η) (η-1) := by
  refine ⟨fun _ hu ↦ width_pos η hu,?_⟩
  have ht := (pick_limit hη).mul_const (log 2)
  have hn : log 2 ≠ 0 := (log_pos (by norm_num : (1:ℝ)<2)).ne'
  rw [mul_assoc,div_mul_cancel₀ _ hn,mul_one] at ht
  refine (ht.sub_const 1).congr' ?_
  filter_upwards [unit_small] with u hu
  have hh := steps_pos hu
  rw [width,point,log_mul hu.1.ne' (by positivity),log_pow]
  have he : log u = -size u := by rw [size,one_div,log_inv,neg_neg]
  rw [he,add_div,neg_div,div_self hh.ne']
  ring

theorem tilt_rate (hk : 0 < K) (hη : 0 ≤ η) : Rate (tilt K η) (-η) := by
  refine ⟨fun _ hu ↦ tilt_pos η hk hu,?_⟩
  have hs : Tendsto (fun u ↦ log K / size u) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop size_top
  have ht := ((hs.sub_const 1).sub (width_rate hη).2)
  rw [show (0:ℝ)-1-(η-1) = -η by ring] at ht
  refine ht.congr' ?_
  filter_upwards [unit_small] with u hu
  have hh := steps_pos hu
  rw [tilt,log_div (mul_pos hk hu.1).ne' (width_pos η hu.1).ne',
    log_mul hk.ne' hu.1.ne',sub_div,add_div]
  have he : log u = -size u := by rw [size,one_div,log_inv,neg_neg]
  rw [he,neg_div,div_self hh.ne']
  ring

end Axis

end Strand

end Hinge

end Prism
end PMix.Fixed
