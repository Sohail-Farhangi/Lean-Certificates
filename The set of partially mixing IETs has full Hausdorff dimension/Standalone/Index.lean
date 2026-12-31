module

public import PartialMixing

@[expose] public section

/-!
# Statement comparison (including the pressure formula), separate from the proof library

Spell out the parameters, the map, the completed-measure conditions and the
two Hausdorff dimensions from scratch. The four examples at the end are
checked by direct application using definitional equality.
-/
open Set MeasureTheory Filter
open scoped Topology ENNReal
noncomputable section
namespace Paper
variable {k : ℕ}

def μ : Measure ℝ := volume.restrict (Ico 0 1)

def start (x : Fin k → ℝ) (i : Fin k) : ℝ :=
  ∑ j with j < i, x j

def T (π : Equiv.Perm (Fin k)) (x : Fin k → ℝ) (t : ℝ) : ℝ := by
  classical
  exact ∑ i, (Ico (start x i) (start x i + x i)).indicator
    (fun y ↦ y + ((∑ j with π j < π i, x j) - start x i)) t

def cuts (g : Bool) (π : Equiv.Perm (Fin k)) (x : Fin k → ℝ) : Prop :=
  (g = true → ∀ i, 0 < start x i → ¬ ContinuousAt (T π x) (start x i))

def PM (S : ℝ → ℝ) (α : ℝ) : Prop :=
  ∀ A B : Set ℝ, NullMeasurableSet A μ → NullMeasurableSet B μ →
    α * μ.real A * μ.real B ≤ liminf (fun n : ℕ ↦ μ.real (A ∩ (S^[n]) ⁻¹' B)) atTop

def PR (S : ℝ → ℝ) (β : ℝ) : Prop :=
  ∃ q : ℕ → ℕ, Tendsto q atTop atTop ∧
    ∀ A : Set ℝ, NullMeasurableSet A μ →
      β * μ.real A ≤ liminf (fun j ↦ μ.real (A ∩ (S^[q j]) ⁻¹' A)) atTop

def P (k : ℕ) (g : Bool) (α : ℝ) : ℝ≥0∞ :=
  ⨆ π : Equiv.Perm (Fin k), dimH ((EuclideanSpace.equiv (Fin k) ℝ).symm ''
    {x | ((∀ i, 0 < x i) ∧ ∑ i, x i = 1) ∧ cuts g π x ∧ PM (T π x) α})

def D (k : ℕ) (g : Bool) (α : ℝ) : ℝ≥0∞ :=
  ⨆ π : Equiv.Perm (Fin k), dimH ((EuclideanSpace.equiv (Fin k) ℝ).symm ''
    {x | ((∀ i, 0 < x i) ∧ ∑ i, x i = 1) ∧ cuts g π x ∧ PM (T π x) α ∧ PR (T π x) (1-α)})

example (hk : 4 ≤ k) (g : Bool) :
    (⨆ π : Equiv.Perm (Fin k), dimH ((EuclideanSpace.equiv (Fin k) ℝ).symm ''
      (⋃ α ∈ Ioo (0:ℝ) 1, {x | ((∀ i, 0 < x i) ∧ ∑ i, x i = 1) ∧
        cuts g π x ∧ PM (T π x) α ∧ PR (T π x) (1-α)}))) = ((k-1 : ℕ) : ℝ≥0∞) ∧
    (⨆ π : Equiv.Perm (Fin k), dimH ((EuclideanSpace.equiv (Fin k) ℝ).symm ''
      (⋃ α ∈ Ioo (0:ℝ) 1, {x | ((∀ i, 0 < x i) ∧ ∑ i, x i = 1) ∧
        cuts g π x ∧ PM (T π x) α}))) = ((k-1 : ℕ) : ℝ≥0∞) :=
  PMix.Lebesgue.theoremA_completed k hk g

example (hk : 4 ≤ k) :
    ∃ α₀ ∈ Ioc (0:ℝ) 1, ∀ α ∈ Ioo 0 α₀, D k false α = P k false α :=
  PMix.Lebesgue.theoremB_completed k hk

open PMix.Lineage in
example (n : ℕ) (hk : 4 ≤ n+2) :
    (∀ i, Tendsto (lighted hk i).p (𝓝[>] 0) (𝓝 ((n+2:ℕ):ℝ))) ∧
    ∃ α₀ ∈ Ioc (0:ℝ) 1, ∀ α ∈ Ioo 0 α₀,
      D (n+2) false α = P (n+2) false α ∧
      (∀ i p, PMix.Fixed.Pressure.IsRoot (lighted hk i).gauge (lighted hk i).tests α p ↔
        p = (lighted hk i).p α) ∧
      IsGreatest (range (fun i ↦ (↑(n+1 : ℕ) : ℝ) -
        (((n+2:ℕ):ℝ) - (lighted hk i).p α) / 2)) (P (n+2) false α).toReal :=
  PMix.Lebesgue.theoremB_pressure_completed n hk

example (hk : 4 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∀ g : Bool, ∃ eP eD : ℝ → ℝ,
      Tendsto eP (𝓝[>] 0) (𝓝 0) ∧ Tendsto eD (𝓝[>] 0) (𝓝 0) ∧
      ∀ α ∈ Ioo (0:ℝ) 1,
        (P k g α).toReal =
          (↑(k-1 : ℕ) : ℝ) - (c + eP α) * (α^(k-1) * Real.log (1/α)) ∧
        (D k g α).toReal =
          (↑(k-1 : ℕ) : ℝ) - (c + eD α) * (α^(k-1) * Real.log (1/α)) :=
  PMix.Lebesgue.theoremC_completed k hk

end Paper

#check PMix.theoremA
#check PMix.Lebesgue.theoremA_completed
#check PMix.Lebesgue.theoremB_completed
#print PMix.Fixed.TheoremB
#print PMix.Fixed.TheoremC
#print PMix.Fixed.Expansion
#check PMix.Fixed.theoremB
#check PMix.Fixed.theoremC
#check PMix.Fixed.Prism.explicitConstant
#check PMix.Lebesgue.theoremB_pressure_completed
#check PMix.Lebesgue.theoremC_completed
#print axioms PMix.Fixed.theoremB
#print axioms PMix.Fixed.theoremC
#print axioms PMix.Fixed.Prism.explicitConstant
#print axioms PMix.Lebesgue.theoremB_pressure_completed
#print axioms PMix.Lebesgue.theoremC_completed
