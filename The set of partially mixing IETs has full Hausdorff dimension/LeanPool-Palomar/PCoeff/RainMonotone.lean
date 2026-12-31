module

public import PCoeff.RainInclude
public import PCoeff.RainLowest
public import PCoeff.RainRecover

/-! # Monotonicity of the start rank at fixed abelian itinerary -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}


namespace Harbor
open Traverse Traverse.Region
variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {M : List (Arrow (Fin k))}
  {y v : Fin k → ℝ} {N : ℕ}

namespace Rain
variable {F G : Set ℝ}


theorem monotone (hp : p.Valid) (hx : ∀ i, 0 < x i) (ht : a ∈ base x)
    (ha : Run p x f n d a) (hb : Run p x f n d b) (hl : a ≤ b) :
    rank (p.iet x) n a a ≤ rank (p.iet x) n b b := by
  cases n with
  | zero => simp [rank]
  | succ n =>
    by_contra! hh
    have hi := inclusion ha.endpt hb.endpt hl hh
    have he (t) (ht : t ∈ base x) :
        p.iet x t ∈ ahead (p.iet x) (n+1) (p.iet x a) (p.iet x b) ↔
        t ∈ ahead (p.iet x) (n+1) a b := by
      simp only [ahead,Set.mem_ofPred_eq]
      have he' := joint hp hx ha hb ht
      constructor <;> intro hv <;> linarith only [he',hv]
    have hm := restricted_equal hp hx (ahead_meas ..) he
    obtain ⟨m,hm₀,h₀⟩ := lowest (p.iet x) a b (n+1) (by omega)
    apply h₀
    clear h₀ hm₀
    induction m with
    | zero => exact (rank_mono (p.iet x) (n+1) b hl).trans_lt hh
    | succ m ih =>
      have ht' := (hp.iet_mapsTo hx).iterate m ht
      have h₁ := (he _ ht').mpr ih
      rw [Function.iterate_succ_apply']
      exact recover hi hm (hp.iet_mapsTo hx ht') (lift_pos hp hx (hp.iet_mapsTo hx ht) h₁) h₁

end Rain
end Harbor
end RankBand
end PMix.Fixed
