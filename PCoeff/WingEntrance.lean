module

public import PCoeff.WingStable

/-! # Unnormalized height at the entrance to the right ray -/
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


def entrance (S : Shining π) (z : Box S) (y : Space (p+2)) :=
  (Suspend.height S.row y ᵥ* S.base.inc) ᵥ* op S z

theorem anchor_entrance (Y : ℤ → Box S) :
    Anchored Y (entrance S (Y 0) (point S.cut S.standard Y 0 true)) := by
  obtain ⟨t,ht,he⟩ := Rear.step S.toChanneled S.base Y 0
  change Rear.row S.toChanneled S.base Y 1 =
    t • entrance S (Y 0) (point S.cut S.standard Y 0 true) at he
  intro l
  obtain ⟨y,hy,hp,hh⟩ := anchor_row Y l
  refine ⟨t⁻¹ • y,fun j ↦ mul_nonneg (inv_pos.mpr ht).le (hy j),?_,?_⟩
  · rw [total_smul]
    exact mul_pos (inv_pos.mpr ht) hp
  rw [smul_vecMul,hh,he,inv_smul_smul₀ ht.ne']

end Wings

end Thread

end PMix.Fixed
