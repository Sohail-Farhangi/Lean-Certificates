module

public import PCoeff.MeshSteps

/-! # An elementary triangular average with two bounded fringes -/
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

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}


variable {K ε : ℝ} {N D : ℕ}

theorem range_sum (g : ℕ → ℝ) (M r : ℕ) (hb : ∀ j < M, |g (r+j)| ≤ K) :
    |∑ j ∈ Finset.range M, g (r+j)| ≤ (M:ℝ)*K := by
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  simpa using (Finset.sum_le_sum (s:=Finset.range M) (f:=fun j ↦ |g (r+j)|)
    (g:=fun _ ↦ K) (fun j hj ↦ hb j (Finset.mem_range.mp hj)))

theorem range_edge (g : ℕ → ℝ) (he : 0 < ε) (hd : N+N ≤ D)
    (ha : ∀ j < D, |g j| ≤ K)
    (hb : ∀ j < D, N ≤ j → j+N ≤ D → |g j| ≤ ε) :
    |∑ j ∈ Finset.range D, g j| ≤ 2*N*K + D*ε := by
  let M := D-(N+N)
  have h : D = N+M+N := by omega
  have h₀ : |∑ j ∈ Finset.range N, g j| ≤ (N:ℝ)*K := by
    simpa using range_sum (K:=K) g N 0 (fun j hj ↦ ha _ (by omega))
  have h₁ := range_sum (K:=ε) g M N (fun j hj ↦ hb _ (by omega) (by omega) (by omega))
  have h₂ := range_sum (K:=K) g N (N+M) (fun j hj ↦ ha _ (by omega))
  conv_lhs => rw [h,Finset.sum_range_add,Finset.sum_range_add]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  have hm : (M:ℝ) ≤ D := by exact_mod_cast (show M ≤ D by omega)
  linarith only [h₀,h₁,h₂,mul_le_mul_of_nonneg_right hm he.le]

end Strand

end Hinge

end Prism
end PMix.Fixed
