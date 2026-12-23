module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Dynamics.Minimal
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp

/-! Distances are natural numbers. The predicates below always ignore zero;
the constructed sets themselves exclude zero. -/
@[expose] public section
noncomputable section
namespace Katznelson
abbrev Torus := AddCircle (1 : ℝ)

def Hits {ι : Type} (α : ι → Torus) (ε : ℝ) (n : ℕ) : Prop :=
  ∀ j, ‖n • α j‖ < ε

def Tests (R : Set ℕ) (d : ℕ) (ε : ℝ) : Prop :=
  ∀ α : Fin d → Torus, ∃ n ∈ R, 0 < n ∧ Hits α ε n

def BohrRank (R : Set ℕ) (d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tests R d ε

def Bohr (R : Set ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → BohrRank R d

def Proper (R : Set ℕ) {C : Type} (c : ℤ → C) : Prop :=
  ∀ n ∈ R, 0 < n → ∀ x : ℤ, c (x + n) ≠ c x

def Colorable (R : Set ℕ) (q : ℕ) : Prop :=
  ∃ c : ℤ → Fin q, Proper R c

def ChromaticRec (R : Set ℕ) : Prop :=
  ∀ q, ¬ Colorable R q

def ChromaticNumber (R : Set ℕ) (q : ℕ) : Prop :=
  Colorable R q ∧ ∀ k < q, ¬ Colorable R k

def Syndetic (A : Set ℤ) : Prop :=
  ∃ F : Finset ℤ, ∀ t : ℤ, ∃ j ∈ F, t + j ∈ A

def Independent (A : Set ℤ) (R : Set ℕ) : Prop :=
  ∀ n ∈ R, 0 < n → ∀ x ∈ A, x + (n : ℤ) ∉ A

def DiffRec (R : Set ℕ) : Prop :=
  ∀ A : Set ℤ, Syndetic A → ¬ Independent A R

end Katznelson
end
