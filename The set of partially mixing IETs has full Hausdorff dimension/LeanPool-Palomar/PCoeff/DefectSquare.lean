module

public import PCoeff.DefectCorners

/-! # A diagnostic square of exact positive area at the base -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Defect
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X] {μ : Measure X} [IsFiniteMeasure μ]
  {W : Axes μ} {k : ℕ} {p : Rows (Fin k)} {x z : Fin k → ℝ} {i j : Fin k}
  {d K M s t a b u v y : ℝ} {P : ℝ → ℝ → X}

open PMix.Fixed.Order
variable {m : Marks p} {g e : ℝ}


variable {Z : Floor W p x z d P} {hm : Measurable (Function.uncurry P)}
  {T : ℝ} (hc : Calibrated Z hm T) (h : Room m x z d g)

namespace Room

omit [IsFiniteMeasure μ] [MeasurableEq X] in
theorem square (hc : Calibrated Z hm T) (h : Room m x z d g) (D : Apart m x d)
    (hs : Separated p (height p z)) (he : e ∈ Ioc 0 d)
    (hu : u ∈ Ico 0 e) (hv : v ∈ Ico 0 e) :
    P (L p x m.l+u) v ∈ pulse W m x z g e := by
  obtain ⟨hl,hr⟩ := corners hc h hs he hu hv
  rw [pulse,mem_preimage,Z.up,add_comm v]
  refine ⟨hl,?_⟩
  rw [mem_preimage,h.transport Z D (m.axis.mid m.hl).2
    ⟨hu.1,hu.2.trans_le he.2⟩ ⟨hv.1,hv.2.trans_le he.2⟩]
  rw [show L p x m.l+u+reach m x = L p x m.r+u by unfold reach; ring,
    show L p z m.l+v+reach m z = L p z m.r+v by unfold reach; ring]
  exact hr

theorem size (hc : Calibrated Z hm T) (h : Room m x z d g) (D : Apart m x d)
    (hs : Separated p (height p z)) (he : e ∈ Ioc 0 d) :
    e*e ≤ T * μ.real (pulse W m x z g e) := by
  let I := Ico 0 e ×ˢ Ico 0 e
  have hi : I ⊆ (cell Z hm m.l).pull (pulse W m x z g e) := by
    rintro ⟨u,v⟩ ⟨hu,hv⟩
    have ht : e ≤ height p z m.l := by
      rw [height_roof]
      linarith only [he.2,h.small,h.good,h.tall m.l]
    exact ⟨⟨⟨hu.1,hu.2.trans_le (he.2.trans (h.wide _))⟩,⟨hv.1,hv.2.trans_le ht⟩⟩,
      square hc h D hs he hu hv⟩
  have hi' : volume.real I = e*e := by
    unfold I
    rw [Measure.volume_eq_prod,measureReal_prod_prod]
    simp [measureReal_def,Real.volume_Ico,he.1.le]
  rw [← hi']
  exact (measureReal_mono hi (measure_ne_top_of_subset inter_subset_left
    (cell Z hm m.l).finite_pane)).trans (hc.dominated (le_refl T) m.l _
      (mark_pulse _ _ _ _ _ _).m)

end Room

end Defect

end PMix.Fixed
