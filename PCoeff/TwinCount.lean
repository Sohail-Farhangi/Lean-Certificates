module

public import PCoeff.TwinToll
public import PCoeff.DockCount

/-! # Balanced occurrences over a single block -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Dock
open PMix.Rauzy Return PMix.Marker Suspend Radial Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {A J l v t b : List (Arrow (Fin k))} {x y z : Space k}
  {g : Gaps r A J} {F G : Set (Space k × Space k)}

open Sector
variable {a : Space k × Space k} {P : Space k × Space k → ℝ}

open PMix.Fixed.Clock Traverse.Twins
variable {u d b' : ℝ} {i j o : Fin k}


namespace Port

theorem later {D E : Port r A J p} (C : Return.Cut r A J) (hs : Standard r)
    (hd : 0 < d) (ha : D.Active d) (he : D.block = E.block)
    (hne : D ≠ E) (hl : D.start.length ≤ E.start.length) :
    D.price + toll A d ≤ E.price := by
  have hh : E.start ++ E.rest = D.start ++ D.rest := by rw [← E.form,← D.form,he]
  obtain ⟨v,hv,hr⟩ := cancel_long hh hl
  have hne' : v ≠ [] := by
    intro hh'
    rw [hh',List.append_nil] at hv
    rw [hh',List.nil_append] at hr
    exact hne (Port.ext hv.symm hr (congrFun he 0))
  unfold price
  rw [hv]
  exact D.step C hs hd ha hne'

theorem count (C : Return.Cut r A J) (hs : Standard r) (hd : 0 < d)
    (w : Block r A J 1) (E : Finset (Port r A J p))
    (h : ∀ D ∈ E, D.Active d ∧ D.block = w) :
    (E.card : ℝ) * toll A d ≤ roof 1 w := by
  apply separated_card E price (toll_pos C hd)
  · exact le_trans (by have := C.log_pos; positivity) (C.linear w)
  · intro D hD
    refine ⟨D.price_nn C,?_⟩
    rw [← (h D hD).2,roof_poslen _ (by decide),D.form]
    exact D.step C hs hd (h D hD).1 D.unfinished
  intro D hD L hL hne
  have he := (h D hD).2.trans (h L hL).2.symm
  exact (le_total D.start.length L.start.length).imp
    (later C hs hd (h D hD).1 he hne) (later C hs hd (h L hL).1 he.symm hne.symm)
end Port

end Dock
end PMix.Fixed
