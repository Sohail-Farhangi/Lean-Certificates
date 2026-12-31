module

public import PCoeff.BackDuel
public import PCoeff.TideBoth

/-! # Turning the right corner upside down -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}

open Prism.Hinge Prism.Hinge.Strand
variable {G : Set ℝ} {A : List (Fin k)}

variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {y X v τ : Fin k → ℝ} {K : ℝ}


namespace Tide
open Prism

open Harbor Traverse Traverse.Region
variable {M N : ℕ} {S : Set ℝ}

namespace Back


open Shape

theorem flipped (hp : z ∈ interior (cone p)) : -z ∈ interior (cone (turn p)) := by
  have hh : Tendsto (fun a : Fin k → ℝ ↦ -a) (𝓝 (-z)) (𝓝 z) := by
    simpa using (continuous_neg.tendsto (-z))
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hh (mem_interior_iff_mem_nhds.mp hp)] with y hy
  change -y ∈ cone p at hy
  have he : - -y ∈ cone (turn p) := by
    rw [cone,mem_ofPred,Mirror.upper,Mirror.lower]
    exact ⟨hy.2,hy.1⟩
  rwa [neg_neg] at he

theorem other (p : Rows (Fin k)) (z : Fin k → ℝ) (i : Fin k) :
    corner (turn p) (-z) i = height p z i - corner p z i := by
  rw [corner,Mirror.upper,Pi.neg_apply,height_eq,corner]
  ring

end Back

end Tide
end RankBand
end PMix.Fixed
