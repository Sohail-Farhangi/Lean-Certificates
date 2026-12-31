module

public import PCoeff.CoinFloor
public import PCoeff.CoinTrim
public import PCoeff.CoinFlow

/-! # A fixed proportion of bounded-roof words with arbitrarily large second size -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Absolute
open PMix.Fixed.Suspend PMix.Rauzy PMix.Window Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {x y z : Fin k → ℝ} {t : ℝ} {i j : Fin k}

variable {s : Finset (Fin k)}

namespace Frame
variable (B : Frame p)

open PMix.Wedge

open PMix.Fixed.Order PMix.Fixed.Return PMix.Marker
variable {a b : Fin k} {L R : List (Fin k)} {A J : List (Arrow (Fin k))} (C : Cut p A J)


theorem abundance {a₀ : ℝ} (D : Margin p A J a₀)
    (h : Axis p a b L R) (hne : L ≠ R) (hc : Clean (A++J))
    (hl : B.Lit J) (hk : 4 ≤ B.dim) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, ∀ N, ∃ n ≥ N,
      ε < (gauge C D).mass (Coin.pool n (Coin.high B.mat t) ∩
        (gauge C D).short (gauge C D).cap n) (gauge C D).b := by
  obtain ⟨h₀,hb⟩ := return_bulk C D
  obtain ⟨ε,he,hr⟩ := hb.trim
  refine ⟨ε,he,fun t ↦ ?_⟩
  obtain ⟨v,hv⟩ := B.force C h hne hc hl hk t
  exact hr _ v hv

end Frame

end Absolute

end PMix.Fixed
