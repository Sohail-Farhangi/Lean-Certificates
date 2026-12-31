module

public import PCoeff.FogDetect
public import PCoeff.HingeLoop

/-! # The predecessor of a loop winner is a third letter -/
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


theorem loop_prev (hk : 3 ≤ k) (ho : (interior (cone p)).Nonempty)
    (L : Loop p i w) : ∃ j, After p.top j w ∧ j ≠ w ∧ j ≠ i := by
  obtain ⟨U,hU⟩ := L.top
  have hi := (L.valid.2.2 i).1
  rw [hU] at hi
  obtain ⟨j,A,hj⟩ := terminal_of ((List.mem_append.mp hi).resolve_right (by simp [L.ne]))
  have ht : After p.top j w := by
    intro x
    have hn := L.valid.1
    rw [hU,hj,List.append_assoc] at hn ⊢
    have hb : (A++[j]++[w]).Nodup := by rwa [List.append_assoc]
    have he : position (A++[j]++[w]) x j = spanLen A x := by
      rw [List.append_assoc]
      exact suffix_position (i:=j) (B:=[w]) hn x
    rw [← List.append_assoc,he,suffix_position hb,spanLen_append]
    simp [spanLen]
  have he : j ≠ w := by
    intro hh
    have hm := ht (1:Fin k → ℝ)
    rw [hh,Pi.one_apply] at hm
    linarith
  refine ⟨j,ht,he,?_⟩
  intro hj'
  subst j
  obtain ⟨B,hB⟩ := L.bottom
  have hb : Terminal p.bottom i := ⟨B++[w],by simpa using hB⟩
  exact no_swap hk L.valid ho L.top hb ht (fun x ↦ (L.link x).symm)

end Strand

end Hinge

end Prism
end PMix.Fixed
