module

public import PCoeff.BeamBand
public import PCoeff.BeamCore

/-! # A tube of controlled area surrounding a whole return tower -/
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


namespace Beam
open PMix.Sectors
variable {n : ℕ} {h g c : ℝ} {hm : Measurable (Function.uncurry P)}


def reach (p : Rows (Fin k)) (x z : Fin k → ℝ) (P : ℝ → ℝ → X) (W : Axes μ)
    (i : Fin k) (r : ℝ) : Set X :=
  {q | ∃ y ∈ Ico 0 (height p z i), ∃ a ∈ Ico (-r) (x i+r), q = W.H.move a (P (L p x i) y)}

omit [IsFiniteMeasure μ] [MeasurableEq X] in
theorem core (Z : Floor W p x z d P)
    (hc : c ∈ Ico (max (-(p.jump x i)) 0) (x i - max (p.jump x i) 0))
    (hy : y ∈ Ico 0 (height p z i)) :
    W.H.move c (P (L p x i) y) ∉ miss W (p.jump x i) (height p z i) := by
  have hl := max_le_iff.mp hc.1
  have hr := lt_sub_iff_add_lt.mp hc.2
  have h : c ∈ Ico 0 (x i) := ⟨hl.2,by linarith only [hr,le_max_right (p.jump x i) 0]⟩
  rw [horizontal Z h hy]
  exact inside Z h ⟨by linarith only [hl.1],by linarith only [hr,le_max_left (p.jump x i) 0]⟩ hy

omit [IsFiniteMeasure μ] [MeasurableEq X] in
theorem cover (Z : Floor W p x z d P) (hs : 0 < |s|)
    (hx : |p.jump x i| + |s| ≤ x i) (hn : |p.jump x i| + b ≤ n * |s|) :
    reach p x z P W i b ∩ miss W (p.jump x i) (height p z i) ⊆
    lapse W |s| (height p z i) n := by
  rintro q ⟨⟨y,hy,a,⟨hl,hr⟩,rfl⟩,h⟩
  refine band hs ?_ ?_ ?_ (fun _ hc ↦ core Z hc hy) h
  · rcases le_total 0 (p.jump x i) with e|e
    · rw [max_eq_right (neg_nonpos.mpr e),max_eq_left e]
      rw [abs_of_nonneg e] at hx
      linarith only [hx]
    rw [max_eq_left (neg_nonneg.mpr e),max_eq_right e]
    rw [abs_of_nonpos e] at hx
    linarith only [hx]
  · exact (max_le (neg_le_abs _) (abs_nonneg _)).trans (by linarith only [hn,hl])
  linarith only [hn,hr,max_le (le_abs_self (p.jump x i)) (abs_nonneg _)]

end Beam
end Defect
end PMix.Fixed
