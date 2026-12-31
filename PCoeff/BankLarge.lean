module

public import PCoeff.BankBalance
public import PCoeff.BankEndpoint

/-! # A dominant tower for a scale-separated hit -/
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


def costFactor (k : ℕ) := (k:ℝ) * (4*k+5) + (2*(k:ℝ)+2)

theorem price_identity (k : ℕ) (D T : ℝ) :
    costFactor k * D * T = entrance k D T + cap k D T + D*T := by
  unfold costFactor entrance room cap
  ring

theorem large (h : Walk p l r) (hw : Widths l x y)
    (hs : Solitary p) (hp : Tracking D T p x z f) (hd : 0 < D) (ht : 0 < T)
    (ho : ∀ i, height p z i ≤ T) (hy : ∀ i, y i ≤ D)
    (hb : costFactor k * D * T < x ⬝ᵥ height p z) :
    ∃ q v X i j, v <+: l ∧ Walk p v q ∧ Widths v x X ∧ Ends q i j ∧
      high D T q X (height q (undo v z)) i ∧
      cap k D T + (x ⬝ᵥ height p z - costFactor k * D * T) <
        credit D q X (height q (undo v z)) i := by
  by_contra! hn
  let E := x ⬝ᵥ height p z - costFactor k * D * T
  have hc : Covers D T E p l x z := fun q v u i j ↦ hn q v u i j
  have hm := (balance h hw hs hp hd ht (sub_nonneg.mpr hb.le) hc).1
  rw [last_zero _ _ hy] at hm
  linarith only [hm,init_le (x:=x) hd ht hp.positive ho,price_identity k D T,mul_pos hd ht]

end Bank

end Traverse
end PMix.Fixed
