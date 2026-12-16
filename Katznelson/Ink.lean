module
public import Katznelson.Quats

/-! Bounded entries made of four independent bits. A unit phase
always admits a bit with real contribution at least 1/2. -/
@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset

abbrev Dir := Bool × Bool
def direction (b : Dir) : ℂ :=
  (if b.1 then -1 else 1) * (if b.2 then Complex.I else 1)

theorem direction_norm (b : Dir) : ‖direction b‖ = 1 := by
  unfold direction
  split_ifs <;> simp

theorem favorable (z : ℂ) (h : ‖z‖ = 1) :
    ∃ b : Dir, 1/2 ≤ (z * direction b).re := by
  by_contra! hn
  have hr := congrArg (fun x : ℝ => x^2) h
  simp only [Complex.sq_norm,Complex.normSq_apply,one_pow] at hr
  have h₁ := hn (true,true)
  have h₂ := hn (true,false)
  have h₃ := hn (false,true)
  have h₄ := hn (false,false)
  simp [direction] at h₁ h₂ h₃ h₄
  nlinarith

variable {Λ ρ : Type}
abbrev Ink (Λ : Type) := Λ × Dir → Bool

def entry (z : Ink Λ) (l : Λ) :=
  ∑ b : Dir, if z (l,b) then direction b else 0

theorem entry_bound (z : Ink Λ) (l : Λ) : ‖entry z l‖ ≤ 4 := by
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (g := fun _ => (1:ℝ)) (fun b _ => ?_)).trans
  · norm_num [Dir]
  split <;> simp [direction_norm]

def probe [Fintype ρ] (z : Ink Λ) (key : ρ → Λ) (c : ρ → ℂ) :=
  ∑ i, c i * entry z (key i)

theorem probe_re [Fintype ρ] (z : Ink Λ) (key : ρ → Λ) (c : ρ → ℂ) :
    (probe z key c).re =
      ∑ u : ρ × Dir, if z (key u.1,u.2) then (c u.1 * direction u.2).re else 0 := by
  simp only [probe,entry,Fintype.sum_prod_type,mul_sum,Complex.re_sum,mul_ite,mul_zero,
    apply_ite Complex.re,Complex.zero_re]

end Katznelson.FiniteRotation
end
