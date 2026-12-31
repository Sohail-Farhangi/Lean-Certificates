module

public import PMix.ComponentAverage

/-! # Near-minimal binary averages -/
@[expose] public section
noncomputable section
namespace PMix.Components
open MeasureTheory Set Filter PMix.Observation
open scoped Topology
variable {X I : Type*} [MeasurableSpace X] {T : I → X → X}
    {μ : Measure X} {A : Set X} {f g : X → ℝ}

def energy (μ : Measure X) (f : X → ℝ) := ∫ x, (f x)^2 ∂μ
def floor (μ : Measure X) (T : I → X → X) (A : Set X) :=
  sInf (energy μ '' {f | Average T A f})

theorem above (h : Average T A f) : floor μ T A ≤ energy μ f := by
  have hb : BddBelow (energy μ '' {g | Average T A g}) := by
    refine ⟨0,?_⟩
    rintro _ ⟨g,_,rfl⟩
    exact integral_nonneg fun x ↦ sq_nonneg _
  exact csInf_le hb ⟨f,h,rfl⟩

def toll (n : ℕ) : ℝ := (1/2)^n
theorem toll_pos (n : ℕ) : 0 < toll n := by unfold toll; positivity

structure Near (μ : Measure X) (T : I → X → X) (A : Set X) (n : ℕ) (f : X → ℝ) : Prop where
  avg : Average T A f
  low : energy μ f ≤ floor μ T A + (toll n)^2

theorem approx (μ : Measure X) (T : I → X → X) (A : Set X) (n : ℕ) :
    ∃ f, Near μ T A n f := by
  have hn : (energy μ '' {g | Average T A g}).Nonempty := ⟨_,_,Average.seed,rfl⟩
  have hh := lt_add_of_pos_right (floor μ T A) (sq_pos_of_pos (toll_pos n))
  obtain ⟨_,⟨g,hg,rfl⟩,h⟩ := exists_lt_of_csInf_lt hn hh
  exact ⟨g,hg,h.le⟩

end PMix.Components
