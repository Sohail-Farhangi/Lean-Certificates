module

public import PCoeff.FlintLimit
public import PCoeff.FlintConstant
public import PCoeff.FlintWide
public import PCoeff.RegionForce

/-! # At a common cut a tall tower forces all wide comparisons to be powers -/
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


namespace Harbor
open Traverse Traverse.Region
variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {M : List (Arrow (Fin k))}
  {y v : Fin k → ℝ} {N : ℕ}

namespace Flint
open Prism.Hinge.Strand Matrix
variable {w : Fin k} {A B : List (Fin k)} {g : Fin k → ℝ}


theorem lock (h : Walk p M q) (hp : p.Valid) (hw : Widths M x y)
    (hx : Normalized x) (hc : ∀ j, height p z j ≤ 1)
    (hh : 0 ≤ height q (undo M z) i)
    (hl : volumeLoss p x f s < height q (undo M z) i * (y i - |s|))
    (hs : Signed q (undo M f)) : multiple q (undo M f) i := by
  obtain ⟨a,b,ha,hb,U,hu,hU,hv⟩ := wide h hp hw hx hc hh hl
  have hy := (h.width_iff.mp hw).1
  have he := constant (h.valid hp) hy hU (directed (h.valid hp) hy hv hs) ha hb
  refine ⟨U.length,List.length_pos_iff.mpr hu,?_⟩
  change row q (vector U - undo M f) = 0 at hv
  rw [he,map_sub,map_smul,sub_eq_zero] at hv
  exact hv.symm

end Flint
end Harbor
end RankBand
end PMix.Fixed
