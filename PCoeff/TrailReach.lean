module

public import PCoeff.TrailGap
public import PCoeff.TrailCross

/-! # A unit coefficient across the wide gap -/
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


theorem reach_gap (hp : p.Valid) (ho : (interior (cone p)).Nonempty)
    {f : Fin k → ℕ} {n : ℕ} (h : k*n < f i) (hb : f j = 0) :
    ∃ m b : Fin k, 0 < f m ∧ n + f b ≤ f m ∧
      (position p.top (Pi.single b 1) m = 1 ∨ position p.bottom (Pi.single b 1) m = 1) := by
  obtain ⟨r,hr⟩ := gap_index f n
  let S := Finset.univ.filter (fun m ↦ (r:ℕ)*n < f m)
  have hm : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    lt_of_le_of_lt (Nat.mul_le_mul_right n (Nat.le_of_lt_succ r.isLt)) h⟩
  have hj : j ∉ S := by simp [S,hb]
  obtain ⟨m,hm',a,ha,he⟩ := crossing_flag hp ho ⟨i,hm⟩ hj
  have hu := (Finset.mem_filter.mp hm').2
  have hl : f a ≤ (r:ℕ)*n := le_of_not_gt fun h' ↦ ha (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,h'⟩)
  have hh := (hr m).resolve_left hu.not_ge
  rw [Nat.add_mul,one_mul] at hh
  exact ⟨m,a,by omega,by omega,he⟩

end Strand

end Hinge

end Prism
end PMix.Fixed
