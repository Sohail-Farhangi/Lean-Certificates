module
public import Covers.Side

/-! Weighted high coordinates need the rotation only when both coefficients are nonzero. -/
@[expose] public section
noncomputable section
namespace Katznelson.Gears
open Finset Palette Probes Spin FiniteRotation Switches
open scoped Real ComplexConjugate

variable {I : Type} {B : I → ℕ} {w : ∀ i, Fin (B i) → ℕ}
    {β : I → ℝ} {K U M : ℕ} {δ : ℝ}

namespace Wheel
variable (C : Wheel B w β M K U δ)

theorem prec : C.η < δ := (le_max_right _ _).trans_lt C.precision

theorem spins {x x' : C.X} (h : C.G x x') {y : C.MasksAt}
    (hf : Peaked (brightness (C.board x y))) (hg : Peaked (brightness (C.board x' y))) :
    dist (C.P x' y) (twist M 1 * C.P x y) < δ := by
  have hd := C.pos.trans (C.le.trans_lt C.prec)
  apply lt_of_le_of_lt _ (show δ/2 < δ by linarith)
  exact C.E.ok 1 _ _ _ _ hf hg
    (fun c => (level_close C.pos.le (C.side h y c.1).score).trans C.gain)
    (fun c hv hu => ((C.side h y c.1).output_close c.2 hv hu).trans C.paid)

end Wheel

end Katznelson.Gears
end
