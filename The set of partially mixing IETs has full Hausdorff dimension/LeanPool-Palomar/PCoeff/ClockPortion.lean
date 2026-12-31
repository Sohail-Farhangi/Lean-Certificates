module

public import PCoeff.RowPreserves
public import PCoeff.Undo

/-! # Each lifted source portion has its original Lebesgue measure -/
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


variable {m : ℕ} {S : Set ℝ}

theorem portion (h : Walk p l r) (hp : p.Valid) (hw : Widths l y x)
    (hm : m < (itinerary l i).length) (hy : Normalized y)
    (hs : S ⊆ piece r.top x i) (hmS : MeasurableSet S) :
    MeasurableSet ((p.iet y)^[m] '' S) ∧ μ.real ((p.iet y)^[m] '' S) = volume.real S := by
  let a := position r.top x i
  have ha : a ∈ piece r.top x i := ⟨le_rfl,lt_add_of_pos_right _ ((h.width_iff.mp hw).1 _)⟩
  let d := a - (p.iet y)^[m] a
  have he : (p.iet y)^[m] '' S = (fun t ↦ t+d) ⁻¹' S := by
    ext t
    constructor
    · rintro ⟨s,hc,rfl⟩
      change (p.iet y)^[m] s + d ∈ S
      rwa [show (p.iet y)^[m] s + d = s by
        unfold d
        linarith only [h.shift hp hw ha (hs hc) hm.le]]
    intro ht
    refine ⟨t+d,ht,?_⟩
    have hh := h.shift hp hw ha (hs ht) hm.le
    unfold d at *
    linarith only [hh]
  have hm' : MeasurableSet ((p.iet y)^[m] '' S) := by
    rw [he]
    exact hmS.preimage (measurable_id.add_const _)
  have hs' : (p.iet y)^[m] '' S ⊆ Ico (0:ℝ) 1 := by
    have hu := h.level_base hp hw i m
    rw [base,hy.2] at hu
    exact (Set.image_mono hs).trans hu
  refine ⟨hm',?_⟩
  rw [μ,measureReal_def,Measure.restrict_apply hm',inter_eq_self_of_subset_left hs',he,
    measure_preimage_add_right]
  rfl

end Clock

end PMix.Fixed
