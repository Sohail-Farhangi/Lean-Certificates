module
public import Katznelson.SwitchKit

/-! The setup phase: the horizontal tolerance may depend on the high map but neither the row count nor the earlier phase and toll scales does. -/
@[expose] public section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {I : Type} [Fintype I] {B : I → ℕ} {w : ∀ i, Fin (B i) → ℕ}
    {β : I → ℝ} {K U : ℕ} {δ : ℝ}

theorem set_phase {δ θ : ℝ} (hd : 0 < δ) (ht : 0 < θ) :
    ∃ η, 0 < η ∧ η ≤ θ ∧ max (π/2*η) η < δ := by
  let η := min θ (δ/(π+2))
  have hp : 0 < η := by unfold η; positivity
  have he : η*(π+2) ≤ δ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨η,hp,min_le_left _ _,max_lt ?_ ?_⟩ <;> nlinarith [mul_pos hp Real.pi_pos]

structure Setup (B : I → ℕ) (β : I → ℝ) (K U : ℕ) (δ : ℝ) where
  E : Blender (Cell B) 2 (δ/2)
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

instance (S : Setup B β K U δ) (j) : NeZero (S.q j) := ⟨(S.small_primes.prime _).ne_zero⟩

theorem set_horizontal {θ η ψ : ℝ} (ht : 0 < θ) (he : 0 < η) (hp : 0 < ψ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ η ∧ ε ≤ 1/2 ∧ 2*ε ≤ θ ∧ ε ≤ ψ := by
  let ε := min (min η (1/2)) (min (θ/2) ψ)
  have h := min_le_left (min η (1/2)) (min (θ/2) ψ)
  have h' := min_le_right (min η (1/2)) (min (θ/2) ψ)
  refine ⟨ε,by unfold ε; positivity,h.trans (min_le_left _ _),h.trans (min_le_right _ _),
    ?_,h'.trans (min_le_right _ _)⟩
  have hh := h'.trans (min_le_left _ _)
  unfold ε
  linarith

end Katznelson.Switches
end
