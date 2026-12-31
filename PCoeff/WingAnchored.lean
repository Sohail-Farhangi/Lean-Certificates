module

public import PCoeff.WingGuard
public import PCoeff.WingMemory

/-! # Normalizing to the height anchored by the entire past -/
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

open PMix.Window.Gate
variable {x y z : Row S.base.dim} {c V β : ℝ}


theorem anchored_near (h : W.Joined Y) (ha : Anchored Y x) :
    ∃ r : ℕ, 0 < r ∧ ∀ᶠ m : ℕ in atTop, ∀ (H : ℕ → Row S.base.dim) (b : ℕ),
      Trail Y (1-((r*m:ℕ):ℤ)) H b (r*m) →
      ‖(hat x - hat (H (b+r*m))) ᵥ* prod Y 1 m‖ ≤ 1 := by
  obtain ⟨V,hv,hv'⟩ := W.bounded h
  obtain ⟨r,hr,hf⟩ := W.memory h (one_le_two.trans hv)
  refine ⟨r,hr,?_⟩
  filter_upwards [hf] with m hm H b hh
  obtain ⟨y,hy,ht,he⟩ := ha (r*m)
  apply ((hv' 1 m).upper _).trans
  rw [← dist_eq_norm,hh.eq le_rfl,← he]
  exact hm _ _ _ hy ht hh.nn hh.pos

end Wings

end Thread

end PMix.Fixed
