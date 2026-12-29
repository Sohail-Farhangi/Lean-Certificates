module
public import Covers.Wheel

/-! Sparse trigger estimates uniform in the output order. -/
@[expose] public section
noncomputable section
namespace Katznelson.Gears
open Finset Palette Probes Spin FiniteRotation Switches
open scoped Real ComplexConjugate

variable {ξ : ℝ}
variable {I : Type} [Fintype I] {B : I → ℕ} {w : ∀ i, Fin (B i) → ℕ}
    {β : I → ℝ} {K U M : ℕ} {δ : ℝ}

namespace Wheel
variable (C : Wheel B w β M K U δ)

def rare (x : C.X) (y : C.MasksAt) :=
  ∃ c : Cell B, scores (C.board x y c.1) c.2 < 4

theorem perMask (h : (Fintype.card (Cell B):ℝ) < ξ*C.N) (y : C.MasksAt) :
    Less ξ (fun x => C.rare x y) :=
  aggregate (P:=fun (c : Cell B) x => scores (C.board x y c.1) c.2 < 4)
    (fun c => (C.data c.1).sparse' _ (y c.1)) (Nat.zero_lt_of_lt C.lower) h

theorem perHigh [DecidableEq I] (h : (Fintype.card (Cell B):ℝ) < ξ*C.N) (x : C.X) :
    Less ξ (fun y => C.rare x y) := by
  classical
  apply aggregate (P:=fun (c : Cell B) y => scores (C.board x y c.1) c.2 < 4)
    _ (Nat.zero_lt_of_lt C.lower) h
  exact fun c => ((C.data c.1).sparse c.2 x).pull
    (fun y : C.MasksAt => y c.1) (fun v => Pi.single c.1 v) (fun _ _ => by simp)

end Wheel

end Katznelson.Gears
end
