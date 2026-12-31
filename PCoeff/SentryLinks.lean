module

public import PCoeff.SentryEcho

/-! # Testing a family of orbit links with varying flight times -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Defect
open PMix.Sectors
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X]
  {μ : Measure X} [IsFiniteMeasure μ] {s t x y K u : ℝ} {E F G : Set X}

variable {W : Axes μ} {d M a b η : ℝ}

variable {R L : ℝ}


namespace Sentry
variable {p : X} {g h : ℝ}


variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    {D : Set Y} {P Q : Y → X}

def bounded (ν : Measure Y) (μ : Measure X) (D : Set Y) (P : Y → X) (K : ℝ) :=
  ∀ A, MeasurableSet A → ν.real (D ∩ P ⁻¹' A) ≤ K * μ.real A

omit [IsFiniteMeasure μ] in
theorem links
    (hP : bounded ν μ D P K) (hQ : bounded ν μ D Q L) (t : ℝ)
    (ho : ∀ w ∈ D, ∃ r : ℝ, Q w = W.V.move r (P w) ∧
      ¬ (W.V.move r (W.H.move s (P w)) ∈ miss W g h ↔ Q w ∈ miss W g h)) :
    ν.real D ≤ (K+2*L)*error W s t := by
  let A := miss W s t
  have ha : MeasurableSet A := measurable W _ _
  let F := W.V.move h ⁻¹' A
  have hf : MeasurableSet F := ha.preimage (W.ver _).measurable
  have hu : D ⊆ D ∩ P ⁻¹' A ∪ (D ∩ Q ⁻¹' A ∪ D ∩ Q ⁻¹' F) := by
    intro w hw
    by_contra hm
    simp only [mem_union,mem_inter_iff,hw,true_and,mem_preimage,not_or] at hm
    obtain ⟨r,he,hn⟩ := ho w hw
    rw [he] at hm hn
    exact hn (echo hm.1 hm.2.1 (by rw [W.V.add]; exact hm.2.2))
  refine (measureReal_mono hu).trans ((measureReal_union_le ..).trans ?_)
  refine (add_le_add (hP _ ha) ((measureReal_union_le ..).trans
    (add_le_add (hQ _ ha) (hQ _ hf)))).trans_eq ?_
  rw [show μ.real F = μ.real A from (W.ver h).measureReal_preimage ha.nullMeasurableSet]
  unfold A error
  ring

end Sentry
end Defect
end PMix.Fixed
