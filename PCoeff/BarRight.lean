module

public import PCoeff.InkAll

/-! # The left end of a displacement detects the right edge of a label -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

variable {v : Fin k → ℝ}


theorem no_right (hp : p.Valid) (hs : Isolated p x w)
    (hz : ∀ m, 0 < height p z m) (hx : ∀ i, 0 < x i)
    (ha : t - |s| ∈ piece p.top x w) (he : t ∉ piece p.top x w)
    (hg : t ∈ good p x v s) : t+p.jump x w ∉ good p x v s := by
  intro hb
  obtain ⟨h₁,h₂⟩ := good_pair hg hb
  have hh := together hp hs hz hx h₁ h₂
  rcases le_total 0 s with hl|hl
  · rw [abs_of_nonneg hl] at ha
    simp only [Edge.first,Edge.last,max_eq_left hl,max_eq_right (neg_nonpos.mpr hl),sub_zero] at hh
    exact he (hh.mp ha)
  · rw [abs_of_nonpos hl] at ha
    simp only [Edge.first,Edge.last,max_eq_right hl,max_eq_left (neg_nonneg.mpr hl),sub_zero] at hh
    exact he (hh.mpr ha)

def After (U : List (Fin k)) (w i : Fin k) : Prop :=
  ∀ x, position U x i = position U x w + x w

theorem right_edge (ht : After p.top w i) (hb : After p.bottom w j)
    (hw : |s| ≤ x w) (hi : |s| ≤ x i) (hj : |s| ≤ x j)
    (h : t ∈ Ico (position p.top x i) (position p.top x i + |s|)) :
    t ∈ piece p.top x i ∧ t+p.jump x w ∈ piece p.bottom x j ∧
    t - |s| ∈ piece p.top x w ∧ t ∉ piece p.top x w := by
  rw [Set.mem_Ico] at h
  simp only [piece,Set.mem_Ico,Rows.jump,not_and,not_lt]
  constructor
  · exact ⟨h.1,by linarith only [h.2,hi]⟩
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,fun _ ↦ ?_⟩ <;> linarith only [ht x,hb x,h.1,h.2,hw,hj]

end Hinge

end Prism
end PMix.Fixed
