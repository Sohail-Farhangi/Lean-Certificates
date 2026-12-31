module

public import PCoeff.MoorExtra

/-! # A short word missing both distinguished labels -/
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


theorem Billed.away (h : Billed p w G X (depth R Q) {i,j} b) (hb : 0 ≤ b)
    (hR : 0 < R) (hu : 0 < u) (ha : 0 < a) (hl : ∀ n, a ≤ Q n)
    (ht : Beam p w G A (R*u)) (hn : o ∈ A) (hi : i ∉ A) (hj : j ∉ A)
    (hh : restricts p w G (gather (outer i j)) R) (hm : m ∉ A)
    (h₁ : Q i = 1) (h₂ : Q j = 1) :
    Paid p w G X (depth R Q) (b*(1/Q m)*(u/a)) := by
  have hc {S : Finset (Fin k)} (he : ∀ n ∈ A, n ∉ S)
      (hd : Billed p w G X (depth R Q) S (b*(1/Q m))) :
      Paid p w G X (depth R Q) (b*(1/Q m)*(u/a)) := by
    refine (hd.take (he _ hn) (ht _ hn S he) hR hu).paid ?_
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hu.le ha (hl o))
      (mul_nonneg hb (div_nonneg zero_le_one (ha.le.trans (hl m))))
  have he (n) (hn : n ∈ A) : n ∉ ({i,j} : Finset (Fin k)) := by
    simp [show n ≠ i by rintro rfl; contradiction,show n ≠ j by rintro rfl; contradiction]
  by_cases hg : Q m = 1
  · exact hc he (by simpa [hg] using h)
  have mi : m ≠ i := by rintro rfl; contradiction
  have mj : m ≠ j := by rintro rfl; contradiction
  exact hc (fun n hn ↦ fun ha' ↦ (Finset.mem_insert.mp ha').elim (by rintro rfl; contradiction) (he n hn))
    (h.take (by simp [mi,mj]) (ready_sum hh mi mj) hR zero_lt_one)

end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
