module

public import PCoeff.WingJoin

/-! # Finite ordinary support and one extra central symbol -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Thread
open PMix.Tree PMix.Window Radial Radial.Plant LocalTest PMix.Rauzy PMix.Marker
open Return Suspend Tape Pressure Deck Peak PMix.Wedge
open Real (exp)
variable {k : ℕ} {π : Equiv.Perm (Fin k)} {S : Shining π} {K L T ρ : ℝ} {n : ℕ}

namespace Wings
variable (W : Wings S K L T n) {Y : ℤ → Box S} {s i : ℤ} {m j : ℕ}

theorem away_center (h : W.Joined Y) (hi : i ≠ 0) : Y i ∈ Set.range W.item := by
  rcases hi.lt_or_gt with hi|hi
  · obtain ⟨ω,_,hω⟩ := h true
    have he := hω (-i-1).toNat
    change Y (0-((-i-1).toNat:ℤ)-1) = _ at he
    rw [show 0-((-i-1).toNat:ℤ)-1 = i by omega] at he
    exact ⟨_,he.symm⟩
  obtain ⟨ω,_,hω⟩ := h false
  have he := hω (i-1).toNat
  change Y (1+((i-1).toNat:ℤ)) = _ at he
  rw [show 1+((i-1).toNat:ℤ) = i by omega] at he
  exact ⟨_,he.symm⟩

theorem finite_range (h : W.Joined Y) : (Set.range Y).Finite := by
  apply ((Set.finite_range W.item).insert (Y 0)).subset
  rintro _ ⟨i,rfl⟩
  by_cases hi : i = 0
  · exact .inl (by rw [hi])
  exact .inr (W.away_center h hi)

end Wings

end Thread

end PMix.Fixed
