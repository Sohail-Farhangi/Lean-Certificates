module

public import PCoeff.BeamRate
public import PCoeff.BeamAccess

/-! # Horizontal propagation across a full band of comparison -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



namespace Defect
open PMix.Sectors
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X]
  {μ : Measure X} [IsFiniteMeasure μ] {s t x y K u : ℝ} {E F G : Set X}

namespace Beam
variable {W : Axes μ} {a b d h g : ℝ} {m n : ℕ} {p : X}


omit [MeasurableEq X] [IsFiniteMeasure μ] in
theorem band (hd : 0 < d) (hg : g + d ≤ b)
    (hl : g ≤ a+n*d) (hr : a-n*d < b)
    (he : ∀ c ∈ Ico g b, W.H.move c p ∉ miss W s h)
    (hm : W.H.move a p ∈ miss W s h) :
    W.H.move a p ∈ lapse W d h n := by
  by_contra hn
  rw [lapse,mem_union,not_or] at hn
  obtain ⟨m,hm',hv|hv⟩ := access hd hg hl hr
  · apply he _ hv
    rw [W.H.add,chain hn.1 hm']
    exact hm
  apply he _ hv
  rw [W.H.add,chain hn.2 hm']
  exact hm

def tube (W : Axes μ) (s h g b d : ℝ) (n : ℕ) : Set X :=
  {q | ∃ a p, q = W.H.move a p ∧ g ≤ a+n*d ∧ a-n*d < b ∧
    ∀ c ∈ Ico g b, W.H.move c p ∉ miss W s h}

theorem extend (hd : 0 < |s|) (hg : g + |s| ≤ b) (W : Axes μ) (x h t : ℝ) (n : ℕ) :
    μ.real (tube W x h g b |s| n ∩ miss W x h) ≤ 4*n*error W s t := by
  refine (measureReal_mono ?_).trans (rate W s h t n)
  rintro q ⟨⟨a,p,rfl,hl,hr,he⟩,hm⟩
  exact band hd hg hl hr he hm

end Beam
end Defect
end PMix.Fixed
