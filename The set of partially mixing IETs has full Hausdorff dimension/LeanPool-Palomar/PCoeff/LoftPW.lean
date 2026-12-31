module

public import PCoeff.LoftMirror

/-! # The prefix matrix as a splitting of the reversed pairing -/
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


namespace Relay
variable {j o h : ℕ} {g v : Fin k → ℝ} {e : ℝ}


namespace Loft
variable {α β : ℝ} {M N : ℕ}

open PMix.Window PMix.Fixed.Absolute.Frame Matrix
variable {w : Fin k} {A : Matrix (Fin k) (Fin k) ℝ}

namespace Reflected
variable {L R : List (Fin k)} {j : Fin k}


def prefixL (L : List (Fin k)) :
    (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) where
  toFun x := position L x
  map_add' x y := funext fun i ↦ position_add L x y i
  map_smul' t x := funext fun i ↦ position_smul L t x i

def pw (L : List (Fin k)) := (LinearMap.toMatrix' (prefixL L))ᵀ

theorem pw_vec (L : List (Fin k)) (x : Fin k → ℝ) :
    x ᵥ* pw L = position L x := by
  rw [pw,vecMul_transpose,LinearMap.toMatrix'_mulVec]
  rfl

theorem pw_entry (L : List (Fin k)) (i j : Fin k) :
    pw L i j = position L (Pi.single i 1) j := by
  rw [← pw_vec,single_vecMul,one_smul]
  rfl

theorem pw_diag (hp : p.Valid) (i : Fin k) : pw p.top i i = 0 := by
  have h := order_pair p.top hp.1 (hp.2.2 i).1 (hp.2.2 i).1
  rw [ite_eq_left rfl] at h
  rw [pw_entry]
  linarith

theorem pw_integer (L : List (Fin k)) (i j : Fin k) : Whole (pw L i j) := by
  rw [pw_entry,← Traverse.Region.vector_one]
  exact grid_position (vector_grid _) L j

end Reflected
end Loft
end Relay
end RankBand
end PMix.Fixed
