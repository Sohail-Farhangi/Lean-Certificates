module

public import NilBohr.ExactSizeLemmas
public import Mathlib.Data.Fintype.Prod

/-!
# The size function on a finite product of unitriangular groups

The block sizes may be different. Minimization over the product lattice
separates into minimizations over its factors. In particular every
minimizing tuple is built from minimizing coordinates.
-/

@[expose] public section
noncomputable section
namespace NilBohr.MatrixProduct

open PolynomialRounding MatrixPolynomialOscillation
open SizeFunction (Unitriangular Lattice)

variable {m : ℕ} {n : Fin m → ℕ}

/-- The product group and its integral lattice in (3.2). -/
abbrev G (n : Fin m → ℕ) := ∀ s, Unitriangular (n s)
abbrev Γ (n : Fin m → ℕ) := ∀ s, Lattice (n s)
abbrev Coordinate (n : Fin m → ℕ) := Σ s, OffDiagonal (n s)

def ν (n : Fin m → ℕ) : ℕ := ∑ s, (n s).choose 2

theorem card_offDiagonal (d : ℕ) : Fintype.card (OffDiagonal d) = d.choose 2 := by
  rw [Fintype.card_subtype]
  simpa only [Fintype.card_fin] using Fintype.card_product_filter_lt (α := Fin d)

theorem card_coordinate (n : Fin m → ℕ) : Fintype.card (Coordinate n) = ν n := by
  simp only [Coordinate, Fintype.card_sigma, card_offDiagonal, ν]

def translate (A : G n) (C : Γ n) : G n :=
  fun s => ⟨(A s).val * (C s).val, unitUpper_mul _ _ (A s).property (C s).property.1⟩

def energy (A : G n) : ℝ := ∑ s, SizeFunction.energy (A s).val

def size (A : G n) : ℝ := ∑ s, SizeFunction.size (A s).val

theorem energy_coordinates (A : G n) :
    energy A = ∑ p : Coordinate n, ((A p.1).val p.2.val.1 p.2.val.2)^2 := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun s _ => SizeFunction.energy_eq_sum_strictUpper (A s).val

theorem size_le_energy (A : G n) (C : Γ n) : size A ≤ energy (translate A C) :=
  Finset.sum_le_sum fun s _ => SizeFunction.size_le (A s).val (C s)

theorem minimizing_iff (A : G n) (C : Γ n) :
    size A = energy (translate A C) ↔
      ∀ s, SizeFunction.size (A s).val = SizeFunction.energy ((A s).val * (C s).val) := by
  constructor
  · intro h s
    apply (SizeFunction.size_le (A s).val (C s)).eq_or_lt.resolve_right
    intro hs
    exact h.not_lt (Finset.sum_lt_sum
      (fun j _ => SizeFunction.size_le (A j).val (C j)) ⟨s, Finset.mem_univ _, hs⟩)
  · exact fun h => Finset.sum_congr rfl fun s _ => h s

theorem exists_minimizer (A : G n) : ∃ C : Γ n, size A = energy (translate A C) := by
  choose C hC using fun s => SizeFunction.exists_minimizer (A s).val (A s).property
  exact ⟨C, (minimizing_iff A C).mpr hC⟩

/-- Equation (3.15), including attainment of the infimum. -/
theorem isLeast_energy (A : G n) :
    IsLeast (Set.range fun C : Γ n => energy (translate A C)) (size A) := by
  obtain ⟨C, hC⟩ := exists_minimizer A
  exact ⟨⟨C,hC.symm⟩, by rintro _ ⟨B,rfl⟩; exact size_le_energy A B⟩

theorem continuous_size (n : Fin m → ℕ) : Continuous (size (n := n)) := by
  apply continuous_finsetSum
  intro s _
  exact SizeFunction.continuous_size.comp (continuous_apply s)

theorem size_bounds (A : G n) : 0 ≤ size A ∧ size A ≤ (ν n : ℝ) / 4 := by
  refine ⟨Finset.sum_nonneg fun s _ => SizeFunction.size_nonneg (A s).val, ?_⟩
  rw [ν, Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_le_sum
  intro s _
  rw [← card_offDiagonal]
  exact SizeFunction.size_le_strictUpper_dimension_bound _ (A s).property

theorem size_translate (A : G n) (C : Γ n) : size (translate A C) = size A :=
  Finset.sum_congr rfl fun s _ => SizeFunction.size_mul_lattice (A s).val (C s)

/-- Every minimizer on a given compact family belongs to a fixed finite
product of sets of lattice corrections. -/
theorem finite_minimizers (K : Set (G n)) (hK : IsCompact K) :
    Set.Finite {C : Γ n | ∃ A ∈ K, size A = energy (translate A C)} := by
  let f (s : Fin m) (A : G n) := (A s).val
  have hc (s : Fin m) : Continuous (f s) := continuous_subtype_val.comp (continuous_apply s)
  have hu (s : Fin m) : ∀ A ∈ f s '' K, UnitUpper A := by
    rintro _ ⟨A, _, rfl⟩
    exact (A s).property
  have hf := Set.Finite.pi fun s =>
    SizeFunction.finite_all_minimizers_on_compact _ (hK.image (hc s)) (hu s)
  apply hf.subset
  rintro C ⟨A,hA,he⟩ s _
  exact ⟨f s A, Set.mem_image_of_mem (f s) hA, (minimizing_iff A C).mp he s⟩

end NilBohr.MatrixProduct
