module

public import PCoeff.TrailSeries

/-! # Assigning a large-scale index to every finite width profile -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}

variable {S : Finset (Fin k)}

variable {f : Fin k → ℕ} {N₀ : ℕ}


theorem marked_level (f : Fin k → ℕ) (j : Fin k) :
    ∃ n : ℕ, (∀ m, f m < (k+1)*(n+1)) ∧ (n = 0 ∨ ∃ i, k*n < f i) := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ f
    (show (Finset.univ : Finset (Fin k)).Nonempty from ⟨j,Finset.mem_univ _⟩)
  let n := f i / (k+1)
  have hu : f i % (k+1) + (k+1)*n = f i := Nat.mod_add_div _ _
  have hl := Nat.mod_lt (f i) (show 0 < k+1 by omega)
  refine ⟨n,?_,?_⟩
  · intro m
    have hm := hi m (Finset.mem_univ _)
    rw [Nat.mul_add,Nat.mul_one]
    omega
  rcases Nat.eq_zero_or_pos n with hn|hn
  · exact Or.inl hn
  right
  refine ⟨i,?_⟩
  rw [Nat.add_mul,one_mul] at hu
  omega

theorem dyad_point (x : ℝ) :
    ∃ n : ℕ, (2:ℝ)^n ≤ max 1 |x| ∧ max 1 |x| < 2*2^n := by
  have he := pow_unbounded_of_one_lt (max 1 |x|) (show (1:ℝ) < 2 by norm_num)
  have h₁ := Nat.find_spec he
  have h₂ : ∀ m < Nat.find he, ¬ max 1 |x| < (2:ℝ)^m := fun _ h ↦ Nat.find_min he h
  generalize Nat.find he = n at h₁ h₂
  cases n with
  | zero => rw [pow_zero] at h₁; exact (h₁.not_ge (le_max_left _ _)).elim
  | succ m =>
    exact ⟨m,not_lt.mp (h₂ m (Nat.lt_succ_self m)),by rwa [pow_succ'] at h₁⟩

end Strand

end Hinge

end Prism
end PMix.Fixed
