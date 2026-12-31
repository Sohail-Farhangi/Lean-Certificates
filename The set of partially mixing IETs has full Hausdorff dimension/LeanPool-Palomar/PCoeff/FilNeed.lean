module

public import PCoeff.FilThird
public import PCoeff.FilHinge

/-! # A narrow predecessor outside the two principal letters -/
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


theorem Cheap.need (hc : Cheap p w x z u) (L : Loop p i w)
    (hx : ∀ j, 0 < x j) (hz : z ∈ cone p)
    (hk : 3 ≤ k) (ho : (interior (cone p)).Nonempty)
    (hs : u * (height p z ⬝ᵥ x) < height p z w * x i) :
    ∃ j, After p.top j w ∧ j ≠ w ∧ j ≠ i ∧
      height p z w * x j ≤ u * (height p z ⬝ᵥ x) ∧ x j < x i := by
  obtain ⟨j,ht,h₁,h₂⟩ := loop_prev hk ho L
  obtain ⟨B,hb⟩ := L.bottom
  have h : End p w B [i] := ⟨L.valid,L.top,hb⟩
  have hi := (L.valid.2.2 j).2
  rw [hb,List.mem_append] at hi
  have hm := hc.hinge h hx hz (hi.resolve_right (by simp [h₁,h₂])) ht
  simp only [spanLen,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hm
  have hh : x j < x i := by
    by_contra! hh
    rw [min_eq_right hh] at hm
    exact hs.not_ge hm
  rw [min_eq_left hh.le] at hm
  exact ⟨j,ht,h₁,h₂,hm,hh⟩

end Strand

end Hinge

end Prism
end PMix.Fixed
