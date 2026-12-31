module

public import PCoeff.RelayLimits
public import PCoeff.RelayJump
public import PCoeff.RelayMean

/-! # Qualifying starts with a fixed boundary coordinate -/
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


def Anchored (p : Rows (Fin k)) (i : Fin k) :=
  ∀ v, height p v = 0 → position p.top v i = 0

theorem Anchored.same (hi : Anchored p i) (hv : height p (v-f) = 0) :
    position p.top v i = position p.top f i := by
  have hh : position p.top (v-f) i = position p.top v i - position p.top f i :=
    (readFlag p.top i).map_sub v f
  exact sub_eq_zero.mp (hh.symm.trans (hi _ hv))

theorem run (hd : 0 < d) (ha : a ∈ good p x f (-d)) :
    ∃ g n, Run p x g n d a ∧ height p (g-f) = 0 := by
  obtain ⟨U,_,h,hv⟩ := ha.2.2
  simp only [first,last,max_eq_right (neg_nonpos.mpr hd.le),neg_neg,max_eq_left hd.le,sub_zero] at h
  exact ⟨vector U,U.length,⟨U,h,rfl,rfl⟩,hv⟩

theorem same_jump (hv : height p (v-f) = 0) : p.jump v = p.jump f := by
  have hh : height p v = height p f := by
    change row p (v-f) = 0 at hv
    rw [map_sub] at hv
    exact sub_eq_zero.mp hv
  rw [height_jump,height_jump,neg_inj] at hh
  exact hh

end Relay
end RankBand
end PMix.Fixed
