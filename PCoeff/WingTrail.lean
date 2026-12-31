module

public import PCoeff.WingRamp
public import PCoeff.WingIntegral
public import PCoeff.IslandUniform
public import PCoeff.GateMove

/-! # Finite pieces of a height trajectory on a joined history -/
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

variable {H : ℕ → Row S.base.dim} {o b e d a l : ℕ} {t B η : ℝ}

structure Trail (Y : ℤ → Box S) (s : ℤ) (H : ℕ → Row S.base.dim) (b d : ℕ) : Prop where
  nn : ∀ j, 0 ≤ H b j
  pos : 0 < Wedge.total (H b)
  step : ∀ j : ℕ, j < d → H (b+j+1) = H (b+j) ᵥ* op S (Y (s+j))

theorem Trail.eq (h : Trail Y s H b d) (hj : j ≤ d) :
    H (b+j) = H b ᵥ* prod Y s j := by
  rw [← as_chain]
  exact Gate.propagate (fun i hi ↦ h.step _ (by omega))

theorem Trail.span (h : Trail Y s H b d) (he : e+l ≤ d) :
    Trail Y (s+e) H (b+e) l := by
  obtain ⟨_,ha⟩ := prod_adm Y s e
  refine ⟨?_,?_,?_⟩
  · rw [h.eq (by omega : e ≤ d)]
    exact ha.nonneg.vec h.nn
  · rw [h.eq (by omega : e ≤ d)]
    exact h.pos.trans_le (ha.inc h.nn)
  · intro j hj
    rw [Nat.add_assoc b e j,h.step _ (by omega),Nat.cast_add,add_assoc]

end Wings

end Thread

end PMix.Fixed
