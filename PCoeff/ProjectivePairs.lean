module

public import PCoeff.ThickTubes

/-! # Averaged projective recollision estimate for finite samples -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {P : Law ι} {Q : Law κ} {y : ι → Space d} {t : κ → ℝ} {r s R A J τ : ℝ}

variable {γ : Type*} [Fintype γ] {T : Law γ} {v : γ → Space d}
variable {C S b H U B V : ℝ} {m : ℕ} {D : γ → ι → ι → ℝ}


def frontCost (d : ℕ) (H U A B : ℝ) :=
  totalCost d (extent U) (spreadCost d H U*A) (spreadCost d H U*B) 3

def pairCost (d : ℕ) (C H U A B : ℝ) :=
  2*costScale d C U*(frontCost d H U A B*9)*(2:ℝ)^d*(2:ℝ)^d

theorem projective_pairs (hd : 1 ≤ d) (hC : 0 < C) (hS : 0 < S)
    (hb : b ∈ Set.Ioc (0:ℝ) 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (Y : Slice y H U) (W : Slice v H U)
    (N : ℕ) (hn : rad N ≤ b)
    (hp : ∀ n < N, Face P y (rad n) ((2:ℝ)^n*A))
    (ht : ∀ n < N, Face T v (rad n) ((2:ℝ)^n*B))
    (hu : ∀ a i j, D a i j ∈ Set.Icc (0:ℝ) 1)
    (hs : ∀ a i j, D a i j = D a j i)
    (act : ∀ a, (∀ i j, D a i j = 0) ∨ Nonempty (Branch y (v a) (D a) C S b)) :
    T.avg (fun a ↦ P.avg (fun i ↦ P.avg (D a i))) ≤ pairCost d C H U A B * S^d*b^(d-1) := by
  obtain ⟨m,hm,h'⟩ := resolution N
  have hF := spread_nn d Y.hn Y.un
  have hv := mul_nonneg (mul_nonneg (costScale_nn d hC Y.un) (pow_pos hS d).le)
    (pow_pos hb.1 (d-1)).le
  have hx := close_pairs (mul_nonneg hF hA) (mul_nonneg hF hB) (extent_pos Y.un).le hv N
    (thicken_all hd Y hm hA N h' hp) (thicken_all hd W hm hB N h' ht)
    (fun a ↦ thicken_tubes hd hC hS hb hn Y W a hu hs act)
  simp only [Law.prod_avg,Law.const] at hx
  refine hx.trans_eq ?_
  unfold pairCost frontCost
  ring

end Radial

end PMix.Fixed
