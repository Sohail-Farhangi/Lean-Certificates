module

public import PCoeff.DefectRead
public import PCoeff.DefectPulse

/-! # Agreement of positive measure has a time and a jump -/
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


variable {w v : List (Fin k)} {r : ℝ}
open scoped Matrix

theorem records.jump (h : records p x z s t r w) (hp : p.Valid) (hx : ∀ i, 0 < x i) :
    p.jump x ⬝ᵥ vector w = s := by
  have he := endpoint hp hx h.2.2.2.1
  unfold first last at he
  rcases le_total s 0 with hs|hs
  · rw [max_eq_left (neg_nonneg.mpr hs),max_eq_right hs] at he
    linarith
  rw [max_eq_right (neg_nonpos.mpr hs),max_eq_left hs] at he
  linarith

theorem records.good (h : records p x z s t r w) (hs : Separated p (height p z))
    (hv : cost (height p z) v = t) :
    r ∈ Edge.good p x (vector v) s :=
  ⟨h.1,h.2.1,w,h.2.2.1,h.2.2.2.1,hs w v (h.2.2.2.2.trans hv.symm)⟩

theorem Room.record_exists (h : Room m x z d g) (Z : Floor W p x z d P)
    (hf : Room.Full p x z P) (hμ : μ.real Set.univ = 1)
    (hs : |s| ≤ d) (ht : 0 < t) (he : error W s t < 1) :
    ∃ w, cost (height p z) w = t ∧ p.jump x ⬝ᵥ vector w = s := by
  have hn : 0 < μ.real (seek W s t) := by rw [seek_mass W hμ]; exact sub_pos.mpr he
  have hn' : (seek W s t).Nonempty := by
    by_contra hh
    rw [Set.not_nonempty_iff_eq_empty.mp hh,measureReal_empty] at hn
    exact lt_irrefl _ hn
  obtain ⟨q,hq⟩ := hn'
  obtain ⟨i,u,hu,y,hy,rfl⟩ := hf q
  rcases lt_or_ge y (L p z i) with hy'|hy'
  · obtain ⟨w,hw⟩ := h.read_low Z hs ht hu ⟨hy.1,hy'⟩ hq
    exact ⟨w,hw.2.2.2.2,hw.jump Z.valid Z.widths⟩
  obtain ⟨w,hw⟩ := h.read_high Z hs ht hu ⟨hy',hy.2⟩ hq
  exact ⟨w,hw.2.2.2.2,hw.jump Z.valid Z.widths⟩

end Defect

end PMix.Fixed
