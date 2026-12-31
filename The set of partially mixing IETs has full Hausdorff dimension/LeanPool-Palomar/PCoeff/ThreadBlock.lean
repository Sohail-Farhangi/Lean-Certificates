module

public import PCoeff.ThreadSolid
public import PCoeff.ThreadMass

/-! # Distinct indecomposable colors cannot share the last occupied block -/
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

variable {v : Fin k → ℝ}

namespace Thread
variable {e : Arrow (Fin k)} {C D : Fin k → List Bool} {y : Fin k → ℝ} {σ : Side}


theorem Pair.not_common (hc : Pair p C) (hp : p.Valid) (hs : Simple p)
    (hz : ∀ o, 0 < height p z o) (ht : p.top = A ++ [w] ∨ p.bottom = A ++ [w])
    (ha : Tail p.top C w) (hb : Tail p.bottom C w) (hw : size C w ≠ 0) : False := by
  have he := hc.kernel
  change row p (_ - _) = _ at he
  rw [map_sub,sub_eq_zero] at he
  apply hc.apart
  by_cases hu : count true C w = 0
  · have hf : count false C w ≠ 0 := by
      intro hf
      exact hw (by rw [size_eq,Pi.add_apply,hu,hf,zero_add])
    have hm := mono hp ha hb false (hc.solid _) hf
    have hv : count true C = count false C w • Pi.single w 1 := by
      apply Shape.ray hp hs ht hz (count_pos _ _)
      change row p _ = _ • row p _
      rw [he]
      exact (congrArg (row p) hm).trans (map_smul ..)
    exact hv.trans hm.symm
  have hm := mono hp ha hb true (hc.solid _) hu
  have hv : count false C = count true C w • Pi.single w 1 := by
    apply Shape.ray hp hs ht hz (count_pos _ _)
    change row p _ = _ • row p _
    rw [← he]
    exact (congrArg (row p) hm).trans (map_smul ..)
  exact hm.trans hv.symm

end Thread

end Hinge

end Prism
end PMix.Fixed
