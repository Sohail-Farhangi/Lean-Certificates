module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- STATEMENT-ONLY comparator input, never imported by the proof. -/
/-!
# The three principal results for partially mixing interval exchanges

The permutation is the final rank of each original interval. The parameter
g requires actual discontinuities when true. NullMeasurableSet refers to
the completion of length measure on [0,1). The pressure description of
the common value in B is additionally certified in CompletedPressure.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology Classical
namespace PMix.Submission

/-- Full dimension of both parameter unions, for either cut convention. -/
theorem theoremA (k : ℕ) (hk : 4 ≤ k) :
  let μ : Measure ℝ := volume.restrict (Ico 0 1)
  let start (x : Fin k → ℝ) (i : Fin k) := ∑ j with j < i, x j
  let T (π : Equiv.Perm (Fin k)) (x : Fin k → ℝ) (t : ℝ) :=
    ∑ i, (Ico (start x i) (start x i + x i)).indicator
      (fun y ↦ y + ((∑ j with π j < π i, x j) - start x i)) t
  let PM (S : ℝ → ℝ) (α : ℝ) :=
    ∀ A B : Set ℝ, NullMeasurableSet A μ → NullMeasurableSet B μ →
      α * μ.real A * μ.real B ≤ liminf (fun n : ℕ ↦ μ.real (A ∩ (S^[n]) ⁻¹' B)) atTop
  let PR (S : ℝ → ℝ) (β : ℝ) :=
    ∃ q : ℕ → ℕ, Tendsto q atTop atTop ∧
      ∀ A : Set ℝ, NullMeasurableSet A μ →
        β * μ.real A ≤ liminf (fun j ↦ μ.real (A ∩ (S^[q j]) ⁻¹' A)) atTop
  let cuts (π : Equiv.Perm (Fin k)) (g : Bool) (x : Fin k → ℝ) :=
    g = true → ∀ i, 0 < start x i → ¬ ContinuousAt (T π x) (start x i)
  let P (π : Equiv.Perm (Fin k)) (g : Bool) (α : ℝ) : Set (Fin k → ℝ) :=
    {x | ((∀ i, 0 < x i) ∧ ∑ i, x i = 1) ∧ cuts π g x ∧ PM (T π x) α}
  let D (π : Equiv.Perm (Fin k)) (g : Bool) (α : ℝ) : Set (Fin k → ℝ) :=
    {x | ((∀ i, 0 < x i) ∧ ∑ i, x i = 1) ∧ cuts π g x ∧ PM (T π x) α ∧ PR (T π x) (1-α)}
  ∀ g : Bool,
    (⨆ π : Equiv.Perm (Fin k), dimH ((EuclideanSpace.equiv (Fin k) ℝ).symm ''
      (⋃ α ∈ Ioo (0:ℝ) 1, D π g α))) = ((k-1 : ℕ) : ℝ≥0∞) ∧
    (⨆ π : Equiv.Perm (Fin k), dimH ((EuclideanSpace.equiv (Fin k) ℝ).symm ''
      (⋃ α ∈ Ioo (0:ℝ) 1, P π g α))) = ((k-1 : ℕ) : ℝ≥0∞) :=
  by sorry

/-- Equality of the two fixed levels throughout a small positive interval. -/
theorem theoremB (k : ℕ) (hk : 4 ≤ k) :
  let μ : Measure ℝ := volume.restrict (Ico 0 1)
  let start (x : Fin k → ℝ) (i : Fin k) := ∑ j with j < i, x j
  let T (π : Equiv.Perm (Fin k)) (x : Fin k → ℝ) (t : ℝ) :=
    ∑ i, (Ico (start x i) (start x i + x i)).indicator
      (fun y ↦ y + ((∑ j with π j < π i, x j) - start x i)) t
  let PM (S : ℝ → ℝ) (α : ℝ) :=
    ∀ A B : Set ℝ, NullMeasurableSet A μ → NullMeasurableSet B μ →
      α * μ.real A * μ.real B ≤ liminf (fun n : ℕ ↦ μ.real (A ∩ (S^[n]) ⁻¹' B)) atTop
  let PR (S : ℝ → ℝ) (β : ℝ) :=
    ∃ q : ℕ → ℕ, Tendsto q atTop atTop ∧
      ∀ A : Set ℝ, NullMeasurableSet A μ →
        β * μ.real A ≤ liminf (fun j ↦ μ.real (A ∩ (S^[q j]) ⁻¹' A)) atTop
  let cuts (π : Equiv.Perm (Fin k)) (g : Bool) (x : Fin k → ℝ) :=
    g = true → ∀ i, 0 < start x i → ¬ ContinuousAt (T π x) (start x i)
  let P (π : Equiv.Perm (Fin k)) (g : Bool) (α : ℝ) : Set (Fin k → ℝ) :=
    {x | ((∀ i, 0 < x i) ∧ ∑ i, x i = 1) ∧ cuts π g x ∧ PM (T π x) α}
  let D (π : Equiv.Perm (Fin k)) (g : Bool) (α : ℝ) : Set (Fin k → ℝ) :=
    {x | ((∀ i, 0 < x i) ∧ ∑ i, x i = 1) ∧ cuts π g x ∧ PM (T π x) α ∧ PR (T π x) (1-α)}
  let p (g : Bool) (α : ℝ) : ℝ≥0∞ :=
    ⨆ π : Equiv.Perm (Fin k), dimH ((EuclideanSpace.equiv (Fin k) ℝ).symm '' P π g α)
  let d (g : Bool) (α : ℝ) : ℝ≥0∞ :=
    ⨆ π : Equiv.Perm (Fin k), dimH ((EuclideanSpace.equiv (Fin k) ℝ).symm '' D π g α)
  ∃ α₀ ∈ Ioc (0:ℝ) 1, ∀ α ∈ Ioo 0 α₀, d false α = p false α :=
  by sorry

/-- A single positive coefficient for the four first-order expansions. -/
theorem theoremC (k : ℕ) (hk : 4 ≤ k) :
  let μ : Measure ℝ := volume.restrict (Ico 0 1)
  let start (x : Fin k → ℝ) (i : Fin k) := ∑ j with j < i, x j
  let T (π : Equiv.Perm (Fin k)) (x : Fin k → ℝ) (t : ℝ) :=
    ∑ i, (Ico (start x i) (start x i + x i)).indicator
      (fun y ↦ y + ((∑ j with π j < π i, x j) - start x i)) t
  let PM (S : ℝ → ℝ) (α : ℝ) :=
    ∀ A B : Set ℝ, NullMeasurableSet A μ → NullMeasurableSet B μ →
      α * μ.real A * μ.real B ≤ liminf (fun n : ℕ ↦ μ.real (A ∩ (S^[n]) ⁻¹' B)) atTop
  let PR (S : ℝ → ℝ) (β : ℝ) :=
    ∃ q : ℕ → ℕ, Tendsto q atTop atTop ∧
      ∀ A : Set ℝ, NullMeasurableSet A μ →
        β * μ.real A ≤ liminf (fun j ↦ μ.real (A ∩ (S^[q j]) ⁻¹' A)) atTop
  let cuts (π : Equiv.Perm (Fin k)) (g : Bool) (x : Fin k → ℝ) :=
    g = true → ∀ i, 0 < start x i → ¬ ContinuousAt (T π x) (start x i)
  let P (π : Equiv.Perm (Fin k)) (g : Bool) (α : ℝ) : Set (Fin k → ℝ) :=
    {x | ((∀ i, 0 < x i) ∧ ∑ i, x i = 1) ∧ cuts π g x ∧ PM (T π x) α}
  let D (π : Equiv.Perm (Fin k)) (g : Bool) (α : ℝ) : Set (Fin k → ℝ) :=
    {x | ((∀ i, 0 < x i) ∧ ∑ i, x i = 1) ∧ cuts π g x ∧ PM (T π x) α ∧ PR (T π x) (1-α)}
  let p (g : Bool) (α : ℝ) : ℝ≥0∞ :=
    ⨆ π : Equiv.Perm (Fin k), dimH ((EuclideanSpace.equiv (Fin k) ℝ).symm '' P π g α)
  let d (g : Bool) (α : ℝ) : ℝ≥0∞ :=
    ⨆ π : Equiv.Perm (Fin k), dimH ((EuclideanSpace.equiv (Fin k) ℝ).symm '' D π g α)
  ∃ c : ℝ, 0 < c ∧ ∀ g : Bool, ∃ eP eD : ℝ → ℝ,
    Tendsto eP (𝓝[>] 0) (𝓝 0) ∧ Tendsto eD (𝓝[>] 0) (𝓝 0) ∧
    ∀ α ∈ Ioo (0:ℝ) 1,
      (p g α).toReal =
        (↑(k-1 : ℕ) : ℝ) - (c + eP α) * (α^(k-1) * Real.log (1/α)) ∧
      (d g α).toReal =
        (↑(k-1 : ℕ) : ℝ) - (c + eD α) * (α^(k-1) * Real.log (1/α)) :=
  by sorry

end PMix.Submission
