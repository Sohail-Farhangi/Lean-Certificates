module

public import PCoeff.HingeSaving
public import PCoeff.HingeCost

/-! # A lower bound on letter mass gives a positive dimension loss -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed


variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}
open Pressure Real Rare
namespace Section
variable {S : Section k} {χ κ t B V : ℝ}



theorem fixed (S : Section k) [MeasurableSpace S.states]
    {μ : Measure S.states} [IsProbabilityMeasure μ] (hk : 4 ≤ k)
    (V : Volumes μ S.gauge S.tests)
    (J : ℝ → Set (Word S.alphabet 1))
    (hm : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ i, MeasurableSet (deleted (S.tests u) (J u) i))
    (hκ : 0 < κ)
    (hd : ∀ᶠ u in 𝓝[>] (0:ℝ), κ ≤ S.gauge.mass (J u) S.gauge.b / scale k u)
    (hs : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ n, (S.tests u).safe n ⊆ keep (J u) n) :
    ∃ c : ℝ, 0 < c ∧ ∀ t, 0 < t → t < c → S.belowOne t := by
  let B := (2*S.gauge.K*(V.hi*V.hi)+1)/(V.lo*κ)
  have hD := mul_pos V.pos hκ
  have hv := V.pos'
  have hK := zero_lt_one.trans_le S.gauge.K_ge
  have hB : 0 < B := div_pos (by positivity) hD
  refine S.saving (V:=(V.hi*V.hi)/(B*(V.lo*κ))) hk hB ?_ ?_
  · filter_upwards [unit_small,hm,hd,hs] with u hu h₁ h₂ h₃
    exact S.cost V _ h₁ hu h₂ h₃ hκ hB
  · rw [← mul_div_assoc,div_lt_iff₀ (mul_pos hB hD),one_mul]
    unfold B
    rw [div_mul_cancel₀ _ hD.ne']
    linarith

end Section
end PMix.Fixed
