module

public import PCoeff.CoinAt

/-! # Uniform cost of seeing a given word at any fixed location -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Coin
open PMix.Fixed.Pressure Real
open scoped Classical
variable {ι : Type*} {n m l r N j d : ℕ} {E F U : Set (List ι)} (G : Gauge ι)

variable (v : List ι)


structure Bulk (G : Gauge ι) (h H : ℝ) : Prop where
  pos : 0 < h
  upper_pos : 0 < H
  low : ∀ n, h ≤ stock G n Set.univ
  high : ∀ n, stock G n Set.univ ≤ H

variable {G} {h H : ℝ} (b : Bulk G h H)
include b

theorem Bulk.occ (hp : m + v.length ≤ n) :
    stock G n (occurs v m) ≤ (G.K * H)^2 * stock G v.length {v} := by
  let S : Set (List ι) := {y | y.take v.length = v}
  have h₁ : stock G (n-m) S ≤ G.K * stock G v.length {v} * H := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (b.high (n-m-v.length))
      (mul_nonneg (zero_le_one.trans G.K_ge) (stock_nn _ _ _)))
    apply upper G (by omega)
    intro x hx y _ he
    change (x ++ y).take v.length = v at he
    rw [← hx,List.take_left] at he
    exact ⟨he,Set.mem_univ _⟩
  calc
    _ ≤ G.K * stock G m Set.univ * stock G (n-m) S := by
      apply upper G (by omega)
      intro x hx y _ he
      change ((x ++ y).drop m).take _ = v at he
      rw [← hx,List.drop_left] at he
      exact ⟨Set.mem_univ _,he⟩
    _ ≤ G.K * H * (G.K * stock G v.length {v} * H) := by
      have hc := b.upper_pos
      have hk := zero_lt_one.trans_le G.K_ge
      exact mul_le_mul (mul_le_mul_of_nonneg_left (b.high _) hk.le) h₁
        (stock_nn _ _ _) (by positivity)
    _ = _ := by ring

end Coin

end PMix.Fixed
