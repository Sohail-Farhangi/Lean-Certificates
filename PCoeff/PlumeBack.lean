module

public import PCoeff.PlumeVolume

/-! # Surjectivity and the exact preimage formula -/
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

namespace Plan
variable (P : Plan k)

theorem onto (ha : 0 < a) (ht : 0 < t) :
    Function.Surjective (P.chart a t) := by
  rintro ⟨x,z⟩
  let v := reflect P.pivot (gather P.rare) z
  refine ⟨(fun m ↦ x m / P.horizontal a t m,fun m ↦ v m / P.vertical t m),?_⟩
  apply Prod.ext
  · change P.expand a t (fun m ↦ x m / P.horizontal a t m) = x
    ext m
    rw [expand_at,mul_div_cancel₀]
    unfold horizontal
    split_ifs <;> positivity
  have hh : P.rise t (fun m ↦ v m / P.vertical t m) = v := by
    ext m
    rw [rise_at,mul_div_cancel₀]
    unfold vertical
    split_ifs <;> positivity
  change P.lift t (fun m ↦ v m / P.vertical t m) = z
  rw [lift,LinearMap.comp_apply,hh]
  exact DFunLike.congr_fun (involution P.gather_one) z

theorem back (ha : 0 < a) (ht : 0 < t) (E : Set (Joint k)) :
    volume E = ENNReal.ofReal (2*(a*t)^(k-1)) * volume (P.chart a t ⁻¹' E) := by
  rw [← P.chart_volume ha ht,image_preimage_eq _ (P.onto ha ht)]

end Plan

end Plume

end Strand

end Hinge

end Prism
end PMix.Fixed
