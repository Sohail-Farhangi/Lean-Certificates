module

public import PCoeff.MoorScale

/-! # A geometric saving at the largest occupied level -/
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

open Dock Return PMix.Marker Radial
variable {R : ℝ} {E J : List (Arrow (Fin k))} {H : Block p E J 1}



namespace Basin
open Cavity Plume
variable {D : ProbeSpace k} {P : Module.End ℝ (Space k)} {Q : Space k}

namespace Moor
variable {G : Set (Joint k)} {Y V₀ : Space k} {S : Finset (Fin k)} {K : ℝ}

variable {N : ℕ} {L : Tags k N}


theorem Graded.gain (h : Graded L v) (hi : v i = 1) :
    ∃ n m, (∀ o, gauge L n ≤ gauge L o) ∧ gauge L n * (1/gauge L m) ≤ (1/2:ℝ)^N := by
  obtain ⟨n,_,hn⟩ := Finset.exists_min_image Finset.univ (gauge L)
    ⟨i,Finset.mem_univ _⟩
  have hl (o) := hn o (Finset.mem_univ _)
  have hx := (hl i).trans_eq (h.one hi)
  have hk : N ≤ k*N := Nat.le_mul_of_pos_left N (Nat.zero_lt_of_lt i.isLt)
  rcases h.high with he|⟨m,hm⟩
  · exact ⟨n,i,hl,by subst N; rw [h.one hi,div_one,mul_one,pow_zero]; exact hx⟩
  rcases lt_max_iff.mp hm with hh|hh
  · refine ⟨n,i,hl,?_⟩
    have h' := (h.small m).disjoint (h.large m) (h.pair m) (Nat.zero_le _ |>.trans_lt hh)
    rw [h.one hi,div_one,mul_one]
    refine (hl m).trans ?_
    rw [gauge,h',pow_zero,div_pow,one_pow]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (hk.trans hh.le))
  refine ⟨n,m,hl,?_⟩
  have h' := (h.large m).disjoint (h.small m) (by rw [mul_comm]; exact h.pair m)
    (Nat.zero_le _ |>.trans_lt hh)
  refine (mul_le_of_le_one_left (one_div_nonneg.mpr (gauge_pos L m).le) hx).trans ?_
  rw [gauge,h',pow_zero,div_one,div_pow,one_pow]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (hk.trans hh.le))

end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
