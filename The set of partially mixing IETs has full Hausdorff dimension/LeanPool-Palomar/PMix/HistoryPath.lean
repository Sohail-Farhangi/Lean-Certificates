module

public import PMix.HistoryReturn

/-! # Accumulating return scales in an infinite limiting path -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ} {D : Settings U.family.A}


structure Path (U : Atlas n) (ω : ℕ → Fin U.L.m) where
  pt : ℕ → U.states ω
  edge : ∀ j, U.Link (pt j).val (pt (j+1)).val

namespace Path
variable (P : U.Path ω) (A : U.Admitted ω D δ)


def scale : ℕ → ℝ
  | 0 => 1
  | j+1 => scale j * (P.pt j).val.2.1

theorem from_start (j : ℕ) :
    Zip.Return (A.layout (P.pt 0)).board (A.layout (P.pt j)).board (P.scale j) := by
  induction j with
  | zero => exact Zip.Return.identity _
  | succ j ih => exact ih.comp (A.returns (P.edge j))

include A in
theorem tends : Tendsto P.scale atTop (𝓝 0) := by
  have hb (j : ℕ) : P.scale j ≤ ((2:ℝ)⁻¹)^j := by
    induction j with
    | zero => simp [scale]
    | succ j ih =>
      rw [scale,pow_succ]
      exact mul_le_mul ih (A.ratio (P.pt j)).2 (A.ratio (P.pt j)).1.le (by positivity)
  exact squeeze_zero (fun j ↦ (P.from_start A j).pos.le) hb
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))

end Path
end PMix.Reversal.Atlas
