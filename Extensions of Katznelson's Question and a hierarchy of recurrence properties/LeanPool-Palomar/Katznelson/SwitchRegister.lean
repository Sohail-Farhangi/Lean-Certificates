module
public import Katznelson.SwitchDial
public import Katznelson.SwitchPipe

/-! Exact coordinate formulas for one triangular move. -/
@[expose] public section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {B : ℕ} {p q : Fin B → ℕ} {U X : Type}
    {k : Ringlets q} {a : Tokens p q U} {b j : Fin B} {i : U} {v : Masks p q}

theorem pushes (k : Ringlets q) (a : Tokens p q U) (v : Masks p q) (b : Fin B) (i : U) :
    (v + hop k a b i).1 b = v.1 b + (a b i).1 := by
  simp [hop,Channels.translate,central,pipe]

theorem keeps (k : Ringlets q) (a : Tokens p q U) (v : Masks p q) (i : U) (h : j ≠ b) :
    (v + hop k a b i).1 j = v.1 j := by
  simp [hop,Channels.translate,central,pipe,Pi.single_eq_of_ne h]

theorem same_reg (k : Ringlets q) (a : Tokens p q U) (v : Masks p q) (i : U) (h : j < b) :
    (v + hop k a b i).2 j = v.2 j := by
  simp [hop,Channels.translate,central,pipe,Pi.single_eq_of_ne h.ne,h.not_gt]

theorem own_reg (k : Ringlets q) (a : Tokens p q U) (v : Masks p q) (b : Fin B) (i : U) :
    (v + hop k a b i).2 b = v.2 b + k b := by
  simp [hop,Channels.translate,central,pipe]

theorem late_reg (k : Ringlets q) (a : Tokens p q U) (v : Masks p q) (i : U) (h : b < j) :
    (v + hop k a b i).2 j = v.2 j + (a b i).2 j := by
  simp [hop,Channels.translate,central,pipe,Pi.single_eq_of_ne h.ne',h]

end Katznelson.Switches
end
