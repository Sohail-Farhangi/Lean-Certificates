module

public import PCoeff.PrismRank
public import Mathlib.Data.ZMod.Basic

/-! # Binary endpoint vectors on one more vertex than labels -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Pairs

variable {e : Arrow (Fin k)}

abbrev Bit := ZMod 2
abbrev V (k : ℕ) := Option (Fin k) → Bit

def point (a : Option (Fin k)) : V k := Pi.single a 1

def Link (x : V k) : Prop := ∃ a b, x = point a + point b

theorem cancel_bit : ∀ b : Bit, b + b = 0 := by decide

theorem cancel_vec (x : V k) : x + x = 0 := funext fun _ ↦ cancel_bit _

theorem read (x : V k) (a : Option (Fin k)) : x ⬝ᵥ point a = x a := by
  rw [point,dotProduct_single_one]

theorem ends {x y : V k} (hx : Link x) (hy : Link y) (h : x ⬝ᵥ y = 1) :
    Link (x+y) := by
  obtain ⟨a,b,rfl⟩ := hx
  obtain ⟨c,d,rfl⟩ := hy
  by_cases h₁ : c = a
  · subst c
    exact ⟨b,d,by rw [add_add_add_comm,cancel_vec,zero_add]⟩
  by_cases h₂ : c = b
  · subst c
    exact ⟨a,d,by rw [add_comm (point a),add_add_add_comm,cancel_vec,zero_add]⟩
  by_cases h₃ : d = a
  · subst d
    exact ⟨b,c,by rw [add_comm (point c),add_add_add_comm,cancel_vec,zero_add]⟩
  by_cases h₄ : d = b
  · subst d
    exact ⟨a,c,by rw [add_add_add_comm,cancel_vec,add_zero]⟩
  rw [dotProduct_add,read,read,Pi.add_apply,Pi.add_apply] at h
  simp [point,h₁,h₂,h₃,h₄] at h

end Pairs
end Prism
end PMix.Fixed
