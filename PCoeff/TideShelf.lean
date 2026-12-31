module

public import PCoeff.HarborRim
public import PCoeff.TideGrows
public import PCoeff.ClockMass

/-! # Boundary strips on an arbitrary consecutive segment of floors -/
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

open Prism.Hinge Prism.Hinge.Strand
variable {G : Set ℝ} {A : List (Fin k)}

variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {y X v τ : Fin k → ℝ} {K : ℝ}


namespace Tide
open Prism

open Harbor
variable {M N : ℕ} {S : Set ℝ}


theorem raw_portion (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hm : m < (itinerary l i).length)
    (hs : S ⊆ piece q.top y i) (hmS : MeasurableSet S) :
    MeasurableSet ((p.iet x)^[m] '' S) ∧ volume.real ((p.iet x)^[m] '' S) = volume.real S := by
  let a := position q.top y i
  have ha : a ∈ piece q.top y i := ⟨le_rfl,lt_add_of_pos_right _ ((h.width_iff.mp hw).1 _)⟩
  let d := a - (p.iet x)^[m] a
  have he : (p.iet x)^[m] '' S = (fun t ↦ t+d) ⁻¹' S := by
    ext t
    constructor
    · rintro ⟨s,hc,rfl⟩
      change (p.iet x)^[m] s + d ∈ S
      rwa [show (p.iet x)^[m] s + d = s by
        unfold d
        linarith only [h.shift hp hw ha (hs hc) hm.le]]
    intro ht
    refine ⟨t+d,ht,?_⟩
    have hh := h.shift hp hw ha (hs ht) hm.le
    unfold d at *
    linarith only [hh]
  have hm' : MeasurableSet ((p.iet x)^[m] '' S) := by
    rw [he]
    exact hmS.preimage (measurable_id.add_const _)
  refine ⟨hm',?_⟩
  rw [he,measureReal_def,measure_preimage_add_right]
  rfl

def shelf (p q : Rows (Fin k)) (x y : Fin k → ℝ) (i : Fin k) (d : ℝ) (m n : ℕ) :=
  ⋃ j ∈ Finset.Ico m n, (p.iet x)^[j] '' frontPart q.top y i d

theorem front_volume (hx : 0 ≤ y i) (hd : 0 ≤ d) (A : List (Fin k)) :
    volume.real (frontPart A y i d) = min (y i) d := by
  have he := headMass_eq A y i d univ
  simp only [headMass,share,univ_inter] at he
  rw [he,Real.volume_real_Ico,add_sub_cancel_left,max_eq_left (le_min hx hd)]

end Tide
end RankBand
end PMix.Fixed
