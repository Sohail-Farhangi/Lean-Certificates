module

public import PCoeff.ClockTubes

/-! # The original integer clock excludes excessive agreement on small inducing intervals -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Clock
open PMix.Rauzy Suspend Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {l v : List (Arrow (Fin k))}
  {x y z : Fin k → ℝ} {i j : Fin k} {a b t : ℝ} {u w : List (Fin k)}


theorem obstruction (hr : Standard r) (hv : Walk r v p)
    (hy : Normalized y) (hpm : PM (p.iet y) a) (ha : 0 ≤ a) (hb : 1-a < b)
    (D : Finset (List (Fin k))) :
    ∃ e : ℝ, 0 < e ∧ ∃ m, ∀ l, Walk p l r → ∀ x, Widths l y x →
      (∀ i, x i ≤ e) → (∀ i, m ≤ (itinerary l i).length) →
      ∀ w ∈ D, w ≠ [] → ∀ E, Covers r x D w E → tick l ⬝ᵥ size E < b := by
  have hp := hv.valid hr.1
  obtain ⟨f,hf⟩ := hv.reverse
  obtain ⟨N,hN⟩ := time_cover hr hf D
  obtain ⟨e,he,m,hh⟩ := Shift.uniform (Order.iet_preserves hp hy) hpm ha N hb
  refine ⟨e,he,m+N,?_⟩
  intro l hl x hx ht hm w hw hw' E hE
  obtain ⟨n,hn,h⟩ := hN l hl m hm w hw hw'
  exact (hE.mass_le hl hp hx hy ht h).trans_lt (hh n hn)

end Clock

end PMix.Fixed
