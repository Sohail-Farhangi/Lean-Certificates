module
public import Katznelson.LocalLemma

/-! Appendix C with a prescribed cyclic output, rather than just a sign. -/
@[expose] public section
noncomputable section
namespace Katznelson.Gears
open Finset Palette Probes Spin FiniteRotation Switches
open scoped Real ComplexConjugate

variable {I : Type} [Fintype I] {B : I → ℕ} {w : ∀ i, Fin (B i) → ℕ}
    {β : I → ℝ} {K U M : ℕ} {δ : ℝ}

structure Wheel (B : I → ℕ) (w : ∀ i, Fin (B i) → ℕ) (β : I → ℝ) (M K U : ℕ) (δ : ℝ) where
  X : Type
  Y : I → Type
  T : Type
  [gx : AddCommGroup X]
  [fx : Fintype X]
  [gy : ∀ i, AddCommGroup (Y i)]
  [fy : ∀ i, Fintype (Y i)]
  [ft : Fintype T]
  [nt : Nonempty T]
  cycle : IsAddCyclic (X × (∀ i, Y i))
  fresh : Dials.Fresh (X × (∀ i, Y i)) U
  mask : ∀ i, IsAddCyclic (Y i)
  coprime : ∀ i j, i ≠ j → (Nat.card (Y i)).Coprime (Nat.card (Y j))
  G : X → X → Prop
  graph : High G K
  loopless : ∀ x, ¬G x x
  cayley : ∀ x y z, G x y → G (z+x) (z+y)
  N : ℕ
  lower : U < N
  E : Blender (Cell B) M (δ/2)
  ε : ℝ
  η : ℝ
  pos : 0 < ε
  le : ε ≤ η
  half : ε ≤ 1/2
  gain : 2*ε ≤ E.tol
  paid : η ≤ E.tol
  precision : max (π/2 * η) η < δ
  data : ∀ i, Channel G (Y i) T (w i) (β i) N E.s ε η

attribute [instance] Wheel.gx Wheel.fx Wheel.gy Wheel.fy Wheel.ft Wheel.nt

namespace Wheel
variable (C : Wheel B w β M K U δ)
abbrev MasksAt := ∀ i, C.Y i
def board (x : C.X) (y : C.MasksAt) : Board B := fun i => (C.data i).line x (y i)
def P (x : C.X) (y : C.MasksAt) := C.E.g (brightness (C.board x y)) (beams (C.board x y))
def bad (x : C.X) (y : C.MasksAt) := light (C.board x y)
end Wheel

end Katznelson.Gears
end
