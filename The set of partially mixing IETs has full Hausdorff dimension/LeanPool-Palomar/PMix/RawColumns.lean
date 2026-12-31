module

public import PMix.Occurrences
public import PMix.Collective

/-! # Exact factorization of the occurrence polynomials -/
@[expose] public section
noncomputable section
open PMix.Tower PMix.Sampling Finset
open scoped Classical
namespace PMix.Columns.Partitions

variable {A : Type*} (P : Partitions A) {p s q : ℕ}

def raw (p q : ℕ) (x : ℝ) (J I : A) : ℂ :=
  ∑ v ∈ P.occ p q J I, phase (x*v)

theorem raw_eq (p q : ℕ) (x : ℝ) (J I : A) :
    P.raw p q x J I =
      ∑ v ∈ range (P.h q J), if v ∈ P.occ p q J I then phase (x*v) else 0 := by
  rw [← sum_filter]
  have he : (range (P.h q J)).filter (· ∈ P.occ p q J I) = P.occ p q J I := by
    ext v
    rw [mem_filter,mem_range]
    exact and_iff_right_of_imp (P.mem_occ)
  rw [he]
  rfl

theorem raw_factor [Nonempty A] (hs : p ≤ s) (hq : s ≤ q) (x : ℝ) (J I : A) :
    P.raw p q x J I = ∑ u ∈ (P.tile hq J).slots,
      phase (x*u) * P.raw p s x ((P.tile hq J).label u) I := by
  rw [P.raw_eq,(P.tile hq J).sum]
  refine sum_congr rfl fun u hu ↦ ?_
  rw [P.raw_eq,mul_sum]
  refine sum_congr rfl fun v hv ↦ ?_
  simp only [P.occ_shift hs (P.tile_embeds hq J hu) (mem_range.mp hv),Nat.cast_add,mul_add,
    phase_add,mul_ite,mul_zero]

def rows (p : ℕ) (x : ℝ) (q : ℕ) (J I : A) :=
    P.raw p q x J I * (P.h p I : ℂ) / P.h q J

theorem rows_eq (p q : ℕ) (x : ℝ) (J I : A) :
    (∑ v ∈ P.occ p q J I, phase (x*v)) =
      (P.h q J:ℂ) * P.rows p x q J I / P.h p I := by
  have h₁ : (P.h q J:ℂ) ≠ 0 := by exact_mod_cast (P.pos _ _).ne'
  have h₂ : (P.h p I:ℂ) ≠ 0 := by exact_mod_cast (P.pos _ _).ne'
  unfold rows raw
  field_simp

end PMix.Columns.Partitions
