module

public import PCoeff.RowShift

/-! # The shifted orbit remains in the open interval -/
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

open Prism.Hinge.Strand Matrix
variable {P W : List (Fin k)}

namespace PrismPair
variable {L J : ℝ}

open scoped Classical
variable {P Q : Span} {D E R : Finset Span}

namespace Loom
variable {A B C F G : Finset ℝ} {q q' o o' : ℝ → ℝ} {ξ η : ℝ → List ℝ}
  {X Y Z H : List ℝ}

namespace RowArc


theorem placed_arc (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hi : PMix.Window.Independent x) (hz : ∀ i, 0 < Suspend.height p z i)
    (hL : L = ∑ i, x i) (ha : a ∈ base x)
    (hf : follows p x U a b) (hm : 0 < U.length) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), follows p x U (a+u) (b+u) ∧
    Arc (p.iet x) (a+u) (b+u) L U.length ∧
    ∀ j ≤ U.length, (p.iet x)^[j] (a+u) = (p.iet x)^[j] a + u := by
  subst L
  filter_upwards [shifted hp hx hf,small_pos,small (sub_pos.mpr ha.2)] with u hu h₁ h₂
  have hat : a+u ∈ base x := ⟨add_nonneg ha.1 h₁.le,by linarith only [h₂]⟩
  refine ⟨hu.1,⟨hm,ending hu.1,orbit_inj hp hx hi hz hat,?_⟩,hu.2⟩
  intro j hj
  have h₃ := (hp.iet_mapsTo hx).iterate j ha
  have h₄ := (hp.iet_mapsTo hx).iterate j hat
  exact ⟨by rw [hu.2 j hj]; exact add_pos_of_nonneg_of_pos h₃.1 h₁,h₄.2⟩

end RowArc
end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
