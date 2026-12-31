module

public import PCoeff.OakAll
public import PCoeff.RankBudget

/-! # A shared volume input for faithful, parity and reversed charts -/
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


namespace Relay
variable {j o h : ℕ} {g v : Fin k → ℝ} {e : ℝ}


namespace Loft
variable {α β : ℝ} {M N : ℕ}


def Funded (p : Rows (Fin k)) : Prop :=
  ∀ {x z : Fin k → ℝ} {s : ℝ}, Standard p → (∀ i, 0 < x i) → PMix.Window.Independent x →
    (∀ i, 0 < height p z i) → s ≠ 0 → ∀ f, Budget p x f s

theorem funded_faithful (hf : Prism.Faithful p) : Funded p :=
  fun hp hx hi hz hs f ↦ RankBand.budget hp.1 hx hi hz hf hs f

theorem Matched.funded (hf : Matched p) : Funded p :=
  fun hp hx hi hz hs f ↦ hf.budget hp hx hi hz hs f

theorem funded_reversal (hk : 4 ≤ k) (hr : p.bottom = p.top.reverse) : Funded p :=
  fun hp hx hi hz hs f ↦ Reflected.all_budget hk hp hr hx hi hz hs f

end Loft
end Relay
end RankBand
end PMix.Fixed
