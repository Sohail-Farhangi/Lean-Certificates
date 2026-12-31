module

public import PCoeff.TwinLengths
public import PCoeff.TwinFamily

/-! # The first of the two free widths is a section gauge -/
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


def readWidth (i : Fin k) (a : Space k × Space k) := a.1 i

theorem read_gauge (p : Rows (Fin k)) (i : Fin k) (F : Set (Space k × Space k)) :
    Shell.Gauge (admissible p ∩ unit p F) (readWidth i) :=
  ⟨(measurable_pi_apply i).comp measurable_fst,fun _ ha ↦ ha.1.1 i,fun _ _ _ ↦ rfl⟩

theorem box_props (hu : u ∈ Ioo (0:ℝ) 1) (hx : x ∈ box i j u) :
    (∀ a, 0 < x a) ∧ (∀ a, x a ≤ 2) ∧ x i ∈ Ioc (1:ℝ) 2 ∧
    ∀ a, a ≠ i → a ≠ j → x a ≤ u * x i := by
  have hh (a) : x a ∈ window i j u a := hx a trivial
  have hi : x i ∈ Ioc (1:ℝ) 2 := by simpa [window] using hh i
  have hb (a) : x a ∈ Ioc (0:ℝ) 2 := by
    have he := hh a
    unfold window at he
    split at he
    · exact ⟨zero_lt_one.trans he.1,he.2⟩
    exact ⟨he.1,he.2.trans (hu.2.le.trans (by norm_num))⟩
  refine ⟨fun a ↦ (hb a).1,fun a ↦ (hb a).2,hi,?_⟩
  intro a ha hc
  have hm : x a ∈ Ioc (0:ℝ) u := by simpa [window,ha,hc] using hh a
  exact hm.2.trans (le_mul_of_one_le_right hu.1.le hi.1.le)

end Dock
end PMix.Fixed
