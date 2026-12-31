module

public import PMix.FreeEstimate
public import PCoeff.LineageFit

/-! # Allowing an arbitrary law on prescribed sites -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Window.Mixed

open PMix.Tree PMix.Wedge Matrix
open scoped Matrix
variable {k : ℕ} {ι η : Type*} [Fintype ι] [Fintype η] {P : Trials ι} {A : ι → Square k} {δ : ℝ}


structure Schedule (P : Trials ι) where
  draw : Trials ι
  forced : ℕ → Prop
  free : ∀ j, ¬ forced j → draw.prob j = P.prob j

instance : CoeFun (Schedule P) (fun _ ↦ ℕ → Prop) := ⟨Schedule.forced⟩

def FreeStep (P : Trials ι) (A : ι → Square k) (δ : ℝ) (m : ℕ) (θ q : ℝ) : Prop :=
  ∀ (h z : Row k), Direction δ h → 0 < altitude h z → ∀ j,
    P.ev j m (fun w ↦ cost θ (h ᵥ* multiply A w) (z ᵥ* multiply A w)) ≤
      cost θ h z * Real.exp (-q)

def Contract (P : Trials ι) (A : ι → Square k) (δ : ℝ) :=
  ∃ (m : ℕ) (θ q : ℝ), 0 < m ∧ 0 < θ ∧ 0 < q ∧ FreeStep P A δ m θ q

end PMix.Window.Mixed
