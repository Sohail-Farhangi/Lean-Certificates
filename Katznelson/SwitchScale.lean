module
public import Katznelson.SwitchChannel

/-! All common scales are displayed to check the order of dependence. The row count involves neither the grid precision nor the high-map tolerance. -/
@[expose] public section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

structure Scale (K d t N J H r m A k T : ℕ) (ε η ν : ℝ)
    (D : Reducer (Fin r) t η) (l : Probes.Axis r m → ℕ) : Prop where
  base : 6 ≤ N
  pos : 0 < k
  grid : Fintype.card (Probes.Axis r m) = k
  cap : k ≤ N^2
  width : 0 < A
  taper : 0 < J
  toll : 0 < H
  index : 0 < T
  samples : T * (64*((H+4*J)*k)) ≤ N^2
  count : r = rows d (4*J) H
  size : (4*(4*A+1)+1)^2*N ≤ m / 2 + 1
  walk : H*k ≤ N^2
  lower : ∀ i, (N^5)^2 < l i
  upper : ∀ i, l i ≤ N^30
  pi : Real.pi ≤ (N^5:ℕ)
  cost : 2*((4*J:ℕ):ℝ)+2 ≤ ν*H
  pay : 0 < ν
  phase : 1/(J:ℝ) ≤ η
  eps : 0 < ε
  tol : ε ≤ D.tol
  horizontal : (4*m:ℕ)*(3/((N^5:ℕ):ℝ))+2*d ≤ ε*A
  threshold : 2 ≤ K
  budget : 3*K ≤ d
  enough : d < k
  separated : 3/((N^5:ℕ):ℝ) < ‖1 - ch 1 (root D.s)‖

variable {K d t N J H r m A k T : ℕ} {ε η ν : ℝ}
    {D : Reducer (Fin r) t η} {l : Probes.Axis r m → ℕ}
    (S : Scale K d t N J H r m A k T ε η ν D l)

include S
theorem Scale.high : High (Horiz l D.s d (N^5)) K :=
  Probes.high S.threshold S.budget (S.enough.trans_eq S.grid.symm)
    S.lower S.pi S.separated

theorem Scale.no_loops (x : Grid l) : ¬ Horiz l D.s d (N^5) x x :=
  loopless (S.enough.trans_eq S.grid.symm) S.separated x

theorem Scale.long : 0 < (H+4*J)*k :=
  Nat.mul_pos (Nat.add_pos_left S.toll _) S.pos

theorem Scale.samples_pos : 0 < N^6 := by
  have hb := S.base
  positivity

end Katznelson.Switches
end
