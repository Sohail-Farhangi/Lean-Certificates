module

public import PCoeff.CoinGain
public import PCoeff.CoinTotal

/-! # Every forceable set has a uniform positive mass along arbitrarily large lengths -/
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

variable {G} {h H : ℝ} (b : Bulk G h H)
include b


theorem Bulk.uniform :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (E : Set (List ι)) (v : List ι), Forces E v →
      ∀ N, ∃ n ≥ N, ε < stock G n E := by
  have h₀ := b.pos
  have h₁ := b.upper_pos
  have h₂ := zero_lt_one.trans_le G.K_ge
  let C := (G.K*H)^2
  have hc : 0 < C := by unfold C; positivity
  refine ⟨min (h/4) (h/4/C*(h/2)*(h/2)),by positivity,fun E v hv N ↦ ?_⟩
  by_cases he : ∃ n ≥ N, h/4 < stock G n E
  · obtain ⟨n,hn,hm⟩ := he
    exact ⟨n,hn,(min_le_left _ _).trans_lt hm⟩
  push Not at he
  let y := stock G v.length {v}
  have hy := atom G v
  have hp : ∃ j : ℕ, h/4 < j * (C*y) := by
    obtain ⟨j,hj⟩ := exists_nat_gt (h/4/(C*y))
    exact ⟨j,(div_lt_iff₀ (mul_pos hc hy)).mp hj⟩
  let j := Nat.find hp
  let n := slot v N j + N
  refine ⟨n,Nat.le_add_left _ _,(min_le_right _ _).trans_lt ?_⟩
  have hm : h/4/C < j*y := (div_lt_iff₀ hc).mpr
    (by rw [mul_assoc,mul_comm y C]; exact Nat.find_spec hp)
  calc
    _ < j*y*(h/2)*(h/2) := by gcongr
    _ = j * (h/2 * (y * (h/2))) := by ring
    _ ≤ _ := by
      apply total G v E (N:=N)
      intro i hi
      apply b.gain v hv he
      · exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _) _
      exact le_of_not_gt (Nat.find_min hp hi)

end Coin

end PMix.Fixed
