module
public import Katznelson.LocalLemma

/-! Parameter bookkeeping for cyclic outputs. -/
@[expose] public section
noncomputable section
namespace Katznelson.Gears
open Finset Palette Probes Spin FiniteRotation Switches
open scoped Real ComplexConjugate

variable {I : Type} [Fintype I] {B : I → ℕ} {w : ∀ i, Fin (B i) → ℕ}
    {β : I → ℝ} {K U M : ℕ} {δ : ℝ}

structure Rack (B : I → ℕ) (β : I → ℝ) (M K U : ℕ) (δ : ℝ) where
  E : Blender (Cell B) M (δ/2)
  η : ℝ
  ε : ℝ
  ν : ℝ
  J : ℕ
  H : ℕ
  r : ℕ
  T : ℕ
  D : Reducer (Fin r) E.s η
  q : Cell B → ℕ
  pos : 0 < ε
  le : ε ≤ η
  half : ε ≤ 1/2
  gain : 2*ε ≤ E.tol
  paid : η ≤ E.tol
  precision : max (π/2 * η) η < δ
  toll : 0 < ν
  hT : 0 < T
  hJ : 6 ≤ J
  hH : 0 < H
  small : U < J
  cells : Fintype.card (Cell B) < J
  spec : ∀ i, 1/(T:ℝ) ≤ β i
  count : r = rows (3*K) (4*J) H
  cost : 2*((4*J:ℕ):ℝ)+2 ≤ ν*H
  total : ∀ i, 2*π*(B i*ν) ≤ η
  rate : 2*π*ν ≤ η
  pi : π ≤ J
  step : 1/(J:ℝ) ≤ η
  tol : ε ≤ D.tol
  small_primes : Dials.Strip q U
  range : ∀ i, J^2 < q i ∧ q i ≤ J^6

instance (S : Rack B β M K U δ) (j) : NeZero (S.q j) := ⟨(S.small_primes.prime _).ne_zero⟩


end Katznelson.Gears
end
