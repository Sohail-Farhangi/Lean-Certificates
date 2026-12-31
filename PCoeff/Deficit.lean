module

public import PCoeff.Greedy

/-! # Charging the deficit only at exceptional starting positions -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Rare

open Pressure
variable {ι X : Type*} (W : Window ι X) {j n i : ℕ}


def deficitAt (G : Gauge ι) (x : X) (c : ℝ) (l : ℤ) (n : ℕ) :=
  c*n + G.d - G.roof n (block W n l x)

def penalty (G : Gauge ι) (x : X) (c : ℝ) (N : ℕ) (l : ℤ) :=
  (stalls G W c l N).indicator (fun _ ↦ c+G.d) x

variable (G : Gauge ι) {c : ℝ} (x : X) (N : ℕ)

theorem penalty_nn (hc : 0 ≤ c) (l : ℤ) : 0 ≤ penalty W G x c N l :=
  Set.indicator_nonneg (fun _ _ ↦ add_nonneg hc G.dpos) _

theorem prefix_deficit (hc : 0 ≤ c) (l : ℤ) (n : ℕ) :
    deficitAt W G x c l n ≤ c*N + G.d + cost (penalty W G x c N) l n := by
  apply greedy (N := N) _ _ (penalty_nn W G x N hc)
  · intro i m hm
    by_cases hs : x ∈ stalls G W c i N
    · refine ⟨1,by omega,by omega,?_⟩
      have hz := (mul_nonneg (Nat.cast_nonneg _) G.zpos.le).trans
        (G.large 1 (block W 1 i x))
      simp only [cost,Finset.sum_range_one,Nat.cast_zero,add_zero,penalty,indicator_of_mem hs,
        deficitAt,Nat.cast_one,mul_one]
      exact sub_le_self _ hz
    change ¬ ∀ j, 0 < j → ∀ hj : j ≤ N,
      G.roof j (Gauge.cut (block W N i x) j hj) < c*j + G.d at hs
    push Not at hs
    obtain ⟨j,hj,hj',hh⟩ := hs
    refine ⟨j,hj,by omega,?_⟩
    exact (sub_nonpos.mpr hh).trans (cost_nn (penalty_nn W G x N hc) _ _)
  · intro i a b
    have he := G.loss (block W a i x) (block W b (i+a) x)
    rw [append_block] at he
    unfold deficitAt
    rw [Nat.cast_add]
    linarith only [he]
  intro i a ha
  have hz := (mul_nonneg (Nat.cast_nonneg _) G.zpos.le).trans (G.large a (block W a i x))
  exact (sub_le_self _ hz).trans (add_le_add (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr ha) hc) le_rfl)

end Rare
end PMix.Fixed
