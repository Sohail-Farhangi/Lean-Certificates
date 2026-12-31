module

public import PCoeff.CoinControl
public import PCoeff.CoinHigh
public import PCoeff.CoinReverse

/-! # Forcing unbounded second size on each non-flat section -/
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


include C in
theorem force (h : Axis p a b L R) (hne : L ≠ R) (hc : Clean (A++J))
    (hl : B.Lit J) (hk : 4 ≤ B.dim) (t : ℝ) :
    ∃ v, Coin.Forces (Coin.high (B.mat (A:=A) (J:=J)) t) v := by
  have : NeZero B.dim := ⟨by omega⟩
  obtain ⟨δ,hd,hd',ha⟩ := B.spread C h.1 hl hk
  obtain ⟨ε,he,he',hr⟩ := B.reverse_adm C h.1 hl hk
  have H := B.pair_control C h.1 hd' he' ha hr
  obtain ⟨F,_,hf⟩ := B.finite_tests C h hne hc
  have ht : Carries B.mat F B.mat := fun i _ ↦ ⟨i,rfl⟩
  exact Coin.force (B.skew_dual h.1) (B.unit_dual h.1)
    (B.skew_symp h.1) (B.symp_unit h.1) hd he (fun w ↦ (H w).1) (fun w ↦ (H w).2)
    ((hf ht (fun i ↦ (ha i).unit)).2.high ha (by omega)) t

end Frame

end Absolute

end PMix.Fixed
