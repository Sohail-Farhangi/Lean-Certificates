module

public import PCoeff.ShiftCone
public import PCoeff.ShiftRays

/-! # The shift inequality holds at every boundary point -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Traverse
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock Matrix
open scoped Matrix Classical
variable {k n m : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {i j o w : Fin k}
  {x y z f τ : Fin k → ℝ} {A B U : List (Fin k)}
  {a b c d s t u : ℝ} {G F : Set ℝ}


theorem closed_bound (h : Walk p l r) (hp : p.Valid)
    (H : Wide r w y d) (hf : Rapid p r l f) (ha : Alive p l w f)
    (hx : ∀ i, 0 ≤ x i) (ht : ∑ i, x i ≤ 2*x w) :
    |displacement p l f x| ≤ tallyCost p f l w x := by
  have ha' : Tendsto (fun a : ℝ ↦ x + a • y) (𝓝[>] (0:ℝ)) (𝓝 x) := by
    have ht' : Continuous (fun a : ℝ ↦ x + a • y) := by fun_prop
    simpa using ht'.continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
  apply le_of_tendsto_of_tendsto
    (((displacement p l f).continuous_of_finiteDimensional.tendsto x).comp ha').abs
    (((cont_tally p f l w).tendsto x).comp ha')
  exact eventually_mem_nhdsWithin.mono fun a he ↦ cone_bound h hp (H.perturb hx ht he) hf ha

end Traverse
end PMix.Fixed
