module

public import PCoeff.BankDominant
public import PCoeff.BankFrameLock

/-! # A dominant tower at area cost -/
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

namespace Bank
open Prism Region
variable {D T K E R : ℝ} {h g : Fin k → ℝ}

theorem weighted (h : Walk p l r) (hw : Widths l x y)
    (hs : Solitary p) (hp : Frame D T p x z f s) (hd : 0 < D) (ht : 0 < T)
    (ho : 1 ≤ T) (hy : ∀ i, y i ≤ D)
    (hb : costFactor k * D * T < x ⬝ᵥ height p z) :
    ∃ q v X i j, v <+: l ∧ Walk p v q ∧ Widths v x X ∧ Ends q i j ∧
      D < X i ∧ |q.jump X i| ≤ k*D ∧ multiple q (undo v f) i ∧
      x ⬝ᵥ height p z - X i * height q (undo v z) i < costFactor k * D * T :=
  dominant_of_tracking h hw hs (hp.tracking hd ht) hd ht (fun i ↦ (hp.small i).trans ho) hy hb

end Bank

end Traverse
end PMix.Fixed
