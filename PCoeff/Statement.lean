module

public import PMix.Manuscript
public import PMix.Bounds

/-! # Fixed coefficients in normalized Euclidean length space -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed


def pm (u : ℝ) : Property := fun T ↦ PM T u

def both (u : ℝ) : Property := fun T ↦ PM T u ∧ PR T (1 - u)

def P (k : ℕ) (g : Bool) (u : ℝ) : ℝ≥0∞ := dimension k g (pm u)

def D (k : ℕ) (g : Bool) (u : ℝ) : ℝ≥0∞ := dimension k g (both u)

def ambient (k : ℕ) : ℝ := ↑(k - 1)

def scale (k : ℕ) (u : ℝ) := u ^ (k - 1) * Real.log (1 / u)

/-- Equality part of Theorem B. Its pressure representation is a further conclusion. -/
def EqualityB : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Ioo 0 ε, D k false u = P k false u

def Expansion (k : ℕ) (F : ℝ → ℝ≥0∞) (c : ℝ) : Prop :=
  Tendsto (fun u ↦ (ambient k - (F u).toReal) / scale k u) (𝓝[>] 0) (𝓝 c)

/-- Theorem C, in ratio-limit form, with one constant for all four versions. -/
def TheoremC : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ c : ℝ, 0 < c ∧
    ∀ g : Bool, Expansion k (P k g) c ∧ Expansion k (D k g) c

end PMix.Fixed
