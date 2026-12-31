module

public import PCoeff.WingStable

/-! # Small thresholds clear all ordinary symbols -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Thread
open PMix.Tree PMix.Window Radial Radial.Plant LocalTest PMix.Rauzy PMix.Marker
open Return Suspend Tape Pressure Deck Peak PMix.Wedge
open Real (exp)
variable {p : ℕ} {π : Equiv.Perm (Fin (p+2))} {S : Shining π} {K L T ρ : ℝ} {n : ℕ}

namespace Wings
variable (W : Wings S K L T n) {Y : ℤ → Box S} {s i : ℤ} {m j : ℕ}

open Matrix
open scoped Matrix
variable {v : Row S.base.dim}

open PMix.Lineage
variable {β c : ℝ} {x : Row S.base.dim}


theorem safe_small :
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ Y, W.Joined Y → ∀ i, i ≠ 0 →
      Y i ∈ Plant.safe (window S.cut S.standard (Return.test S.row S.L S.R) u) := by
  have h (a : W.alphabet) := safe_alphabet S.cut S.standard _
    (fades S.cut S.standard S.bent S.swept) (Set.finite_range (W.item a).word)
  filter_upwards [eventually_all.mpr h] with u hu Y hy i hi
  obtain ⟨a,ha⟩ := W.away_center hy hi
  rw [← ha]
  exact hu a _ _ (fun j ↦ ⟨j,rfl⟩)

end Wings

end Thread

end PMix.Fixed
