module

public import PCoeff.RainInterpolate
public import PCoeff.RainWord
public import PCoeff.RainMonotone
public import PCoeff.RankAperiodic

/-! # Successful starts in one rank form a single interval -/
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


namespace Harbor
open Traverse Traverse.Region
variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {M : List (Arrow (Fin k))}
  {y v : Fin k → ℝ} {N : ℕ}

namespace Rain
variable {F G : Set ℝ}


def tile (p : Rows (Fin k)) (x f : Fin k → ℝ) (n : ℕ) (d t : ℝ) :=
  {a ∈ base x | Run p x f n d a ∧ rank (p.iet x) n a a = t}

theorem connected (hp : p.Valid) (hx : ∀ i, 0 < x i) (hi : PMix.Window.Independent x)
    (hz : ∀ i, 0 < height p z i) :
    Set.OrdConnected (tile p x f n d t) := by
  constructor
  rintro a ⟨ha,hu,h₁⟩ b ⟨hb,hv,h₂⟩ c ⟨h₃,h₄⟩
  have hc : c ∈ base x := ⟨ha.1.trans h₃,h₄.trans_lt hb.2⟩
  have hw : Run p x f n d c := by
    obtain ⟨U,hU,lU,hf⟩ := hu
    obtain ⟨V,hV,lV,hg⟩ := hv
    have he : U = V := by
      cases n with
      | zero => rw [List.length_eq_zero_iff.mp lU,List.length_eq_zero_iff.mp lV]
      | succ n =>
        exact word hp hx hU hV lU lV (hf.trans hg.symm) (orbit_inj hp hx hi hz ha)
          (orbit_inj hp hx hi hz hb) (h₁.trans h₂.symm)
    subst V
    exact ⟨U,by rw [show c-d = a-d+(c-a) by ring]; exact interpolate hp hx hU hV h₃ h₄,lU,hf⟩
  exact ⟨hc,hw,le_antisymm ((monotone hp hx hc hw hv h₄).trans_eq h₂)
    (h₁.symm.trans_le (monotone hp hx ha hu hw h₃))⟩

end Rain
end Harbor
end RankBand
end PMix.Fixed
