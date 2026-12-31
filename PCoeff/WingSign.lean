module

public import PCoeff.WingIntegral
public import PCoeff.WingQuality

/-! # A uniform bound on the length required to sign a fixed integral column -/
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

open Matrix
open scoped Matrix
variable {v : Row S.base.dim}

theorem extend_sign {d m : ℕ} (hd : d ≤ m)
    (h : Signed (prod Y (i-d) d *ᵥ v)) : Signed (prod Y (i-m) m *ᵥ v) := by
  obtain ⟨a,ha⟩ := prod_adm Y (i-m) (m-d)
  have he := prod_add Y (i-m) (m-d) d
  rw [Nat.sub_add_cancel hd,show i-m+((m-d:ℕ):ℤ) = i-d by omega] at he
  rw [he,← mulVec_mulVec]
  exact h.mul ha

theorem uniform_sign (h : W.Joined Y) (hg : Grid v) (hv : v ≠ 0) :
    ∃ m : ℕ, ∀ i : ℤ, Signed (prod Y (i-m) m *ᵥ v) := by
  obtain ⟨d,hd⟩ := (W.sign h hg hv).exists
  have hl (j : Fin (d+1)) : ∀ᶠ m : ℕ in atTop,
      Signed (prod Y (-(m:ℤ)) m *ᵥ (prod Y 0 j.val *ᵥ v)) := by
    obtain ⟨ha,hb⟩ := prod_grid Y 0 j.val hg hv
    filter_upwards [W.sign h ha hb] with m hm
    exact hm _ (.inl (by omega))
  obtain ⟨m,hm⟩ := (eventually_all.mpr hl).exists
  refine ⟨m+d,fun i ↦ ?_⟩
  by_cases ho : Ordinary (i-d) d
  · exact extend_sign (Nat.le_add_left d m) (hd _ ho)
  unfold Ordinary at ho
  let j : Fin (d+1) := ⟨i.toNat,by omega⟩
  have hj : (j.val:ℤ) = i := by change (i.toNat:ℤ) = i; omega
  apply extend_sign (d := m+j.val) (by omega)
  rw [show i-((m+j.val:ℕ):ℤ) = -(m:ℤ) by omega,prod_add,neg_add_cancel,← mulVec_mulVec]
  exact hm j

end Wings

end Thread

end PMix.Fixed
