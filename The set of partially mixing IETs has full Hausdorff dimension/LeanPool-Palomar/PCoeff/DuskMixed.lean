module

public import PCoeff.DuskClose
public import PCoeff.SpanAlarm

/-! # The coefficient of the crossing winner is one -/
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
open Mosaic PMix.Fixed.Prism.Hinge.Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

namespace Dusk
variable {S : Finset (Fin k)} {δ D : ℝ}

def diff (p : Rows (Fin k)) (σ : Side) (i j : Fin k) :
    (Fin k → ℝ) →ₗ[ℝ] ℝ :=
  (readFlag (p.losing σ) j + LinearMap.proj j) -
    (readFlag (p.winning σ) i + LinearMap.proj i)

theorem diff_at (p : Rows (Fin k)) (σ : Side) (i j : Fin k) (y : Fin k → ℝ) :
    diff p σ i j y = tip (p.losing σ) y j - tip (p.winning σ) y i := rfl

theorem mixed (he : Step p e q) (hp : p.Valid) (hw : WidthStep e x y)
    (hi : e.winner ∈ S) (hj : e.loser ∉ S)
    (hc : Close q y S b) (hb : k*b ≤ δ*y e.loser) :
    ∃ m n, y ∈ Hazard.Span.strip (diff q e.side m n) e.winner e.loser δ := by
  have hy := (he.width_iff.mp hw).1
  have hq := he.valid hp
  obtain ⟨m,hm⟩ := late (q.winning e.side) y hj
  obtain ⟨n,hn⟩ := late (q.losing e.side) y hj
  refine ⟨m,n,?_,(hc _ m n hm hn).trans hb⟩
  have hx : tip (q.losing e.side) y e.winner ≤ tip (q.losing e.side) y n := by
    rw [linked he hp hw]
    exact (le_add_of_nonneg_right (hy e.loser).le).trans (hn.2 _ hj)
  have hu := (last_bound (hq.losing _) hy (show e.winner ≠ n from
    fun h ↦ hn.1 (h ▸ hi))).mpr hx
  have hm' : m ≠ e.winner := fun h ↦ hm.1 (h.symm ▸ hi)
  have h₁ : tip (q.winning e.side) (Pi.single e.winner 1) m = 0 := by
    rw [tip,Pi.single_eq_of_ne hm',add_zero]
    rcases Shape.rank0 (hq.winning e.side).1 (fun o ↦ (hy o).le)
      ((hq.winning _).2 e.winner) ((hq.winning _).2 m) with h|⟨_,h⟩
    · exact h
    have h₂ : Whole (q.winning e.side) := hq.winning _
    exact ((h₂.strict hy m).not_ge ((win_post he hp hw).symm.le.trans h)).elim
  rw [diff_at,hu,h₁,sub_zero]

end Dusk

end Strand

end Hinge

end Prism
end PMix.Fixed
