module

public import PCoeff.WingPieces

/-! # Applying a prepared ordinary-word frequency test -/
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


theorem prepared (h : W.Joined Y) : ∀ᶠ m : ℕ in atTop, ∀ (s : ℤ)
    (H : ℕ → Row S.base.dim) (b : ℕ), Ordinary s (W.test.lag*m+m) →
    Trail Y s H b (W.test.lag*m+m) →
    ∀ t ∈ band W.test.test.B (H (b+W.test.lag*m)),
      W.test.test.a*m <
        ((hits H (W.test.test.η/2) t (b+W.test.lag*m) m).card:ℝ) := by
  filter_upwards [eventually_ge_atTop W.N,W.test.detects] with m hm hd
  intro s H b hs hh t ht
  obtain ⟨u,w,hu,hw,he,hf,hg⟩ := W.two_pieces h hs (by omega)
  rw [W.hits_read hf (hh.span le_rfl)]
  rw [hh.eq (by omega : W.test.lag*m ≤ W.test.lag*m+m),
    W.decode he] at ht ⊢
  exact hd u w hu hw hg (H b) hh.nn hh.pos t ht

end Wings

end Thread

end PMix.Fixed
