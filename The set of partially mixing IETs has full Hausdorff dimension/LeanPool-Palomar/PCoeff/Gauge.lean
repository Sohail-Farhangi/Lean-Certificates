module

public import PCoeff.Continuity
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! # Weights of rectangular blocks of split returns -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Pressure


abbrev Word (ι : Type*) (n : ℕ) := Fin n → ι

abbrev Language (ι : Type*) := ∀ n, Set (Word ι n)

/-- The roof of a nonempty word is the logarithm of the sum of entries of
its return matrix. The empty word is assigned log size zero. -/
structure Gauge (ι : Type*) where
  roof : ∀ n, Word ι n → ℝ
  z : ℝ
  a : ℝ
  b : ℝ
  d : ℝ
  zpos : 0 < z
  apos : 0 ≤ a
  ab : a < b
  dpos : 0 ≤ d
  unit : ∀ w, roof 0 w = 0
  large : ∀ n w, n * z ≤ roof n w
  add : ∀ {m n} (u : Word ι m) (v : Word ι n),
    roof (m+n) (Fin.append u v) ≤ roof m u + roof n v
  loss : ∀ {m n} (u : Word ι m) (v : Word ι n),
    roof m u + roof n v ≤ roof (m+n) (Fin.append u v) + d
  moment : Summable (fun w ↦ Real.exp (-a * roof 1 w))

namespace Gauge
open Real
variable {ι : Type*} (G : Gauge ι) {p q : ℝ} {m n : ℕ}

def wt (p : ℝ) (w : Word ι n) := exp (-p * G.roof n w)
def K := exp (G.b * G.d)

theorem K_ge : 1 ≤ G.K := Real.one_le_exp_iff.mpr (mul_nonneg (G.apos.trans G.ab.le) G.dpos)
theorem wt_pos (p : ℝ) (w : Word ι n) : 0 < G.wt p w := exp_pos _

theorem mono_wt (hp : p ≤ q) (w : Word ι n) : G.wt q w ≤ G.wt p w :=
  exp_le_exp.mpr <| mul_le_mul_of_nonneg_right (neg_le_neg hp)
    ((mul_nonneg (Nat.cast_nonneg _) G.zpos.le).trans (G.large _ _))

theorem wt_lower (hp : G.a ≤ p) (u : Word ι m) (v : Word ι n) :
    G.wt p u * G.wt p v ≤ G.wt p (Fin.append u v) := by
  unfold wt
  rw [← exp_add,← mul_add,exp_le_exp]
  exact mul_le_mul_of_nonpos_left (G.add u v) (neg_nonpos.mpr (G.apos.trans hp))

theorem wt_upper (hp : p ∈ Icc G.a G.b) (u : Word ι m) (v : Word ι n) :
    G.wt p (Fin.append u v) ≤ G.K * (G.wt p u * G.wt p v) := by
  unfold wt K
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (G.loss u v) (G.apos.trans hp.1),
    mul_le_mul_of_nonneg_right hp.2 G.dpos]

end Gauge
end Pressure
end PMix.Fixed
