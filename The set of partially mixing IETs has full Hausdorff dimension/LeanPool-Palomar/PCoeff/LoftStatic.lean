module

public import PCoeff.LoftWhole
public import PCoeff.LoftParity
public import PCoeff.LoftRim

/-! # The static parity criterion for two prefix classes -/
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

open PMix.Window PMix.Fixed.Absolute.Frame Matrix
variable {w : Fin k} {A : Matrix (Fin k) (Fin k) ℝ}


def OddAt (p : Rows (Fin k)) (A : Matrix (Fin k) (Fin k) ℝ) (w : Fin k) :=
  ∀ v : Fin k → ℝ, Grid v → Suspend.height p v = 0 → |position p.top v w| = 1 →
    ∀ t : ℝ, Whole t → Q A v ≠ 2*t

theorem separated (hp : p.Valid) (hx : ∀ i, 0 < x i) (hi : Independent x)
    (hz : ∀ i, 0 < Suspend.height p z i) (hd : 0 < d)
    (h : Split p A) (ho : OddAt p A w) : Gap p x d w := by
  intro a b n l f g ha hb h₁ h₂ hv hn
  have hg := (run_grid h₂).sub (run_grid h₁)
  have hw : Whole (position p.top (g-f) w) := grid_position hg _ _
  rcases hw.one_or_two hn with hu|hu
  · have ht : Whole (adjustment (p.iet x) n l a b d) :=
      (pay_whole ..).sub (pay_whole ..)
    have he : adjustment (p.iet x) n l a b d ≠ 0 := by
      intro he
      obtain ⟨i,hi',h₃⟩ := h.parity hp hx hd (orbit_inj hp hx hi hz ha) h₁
      obtain ⟨j,hj,h₄⟩ := h.parity hp hx hd (orbit_inj hp hx hi hz hb) h₂
      obtain ⟨t,ht',h₅⟩ := h.shift hg (run_grid h₁) hv
      rw [sub_add_cancel] at h₅
      apply ho _ hg hv hu _ ((hj.sub hi').sub ht')
      rw [adjustment] at he
      linarith only [he,h₃,h₄,h₅]
    linarith only [ht.large he,hu]
  exact hu.trans (le_add_of_nonneg_right (abs_nonneg _))

def Matched (p : Rows (Fin k)) :=
  ∃ w : Fin k, Two p w ∧ ∃ A, Split p A ∧ OddAt p A w

theorem Matched.bound (h : Matched p) (hp : Standard p) (hx : ∀ i, 0 < x i)
    (hi : Independent x) (hz : ∀ i, 0 < Suspend.height p z i) (hd : 0 < d)
    (f : Fin k → ℝ) : rim p x f (-d) ≤ d := by
  obtain ⟨w,ht,A,hA,hq⟩ := h
  exact head_bound hp hx hi hz hd ht (separated hp.1 hx hi hz hd hA hq) f

end Loft
end Relay
end RankBand
end PMix.Fixed
