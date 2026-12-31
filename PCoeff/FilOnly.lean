module

public import PCoeff.FilAlign
public import PCoeff.FilFan

/-! # A single narrow coordinate forces the exact fan formula -/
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


theorem Cheap.only (hc : Cheap p w x z u) (L : Loop p i w)
    (hx : ∀ m, 0 < x m) (hz : z ∈ cone p)
    (hk : 3 ≤ k) (ho : (interior (cone p)).Nonempty)
    (hs : u * (height p z ⬝ᵥ x) < height p z w * x i)
    (hb : ∀ m, m ≠ j → x i ≤ x m) :
    Fan p i j w ∧ x j < x i ∧ height p z w * x j ≤ u * (height p z ⬝ᵥ x) := by
  obtain ⟨m,ht,_,_,hm,hn⟩ := hc.need L hx hz hk ho hs
  have he : m = j := Classical.byContradiction fun h ↦ hn.not_ge (hb m h)
  subst m
  obtain ⟨n,ha⟩ := Terminal.next L.top L.valid.1 (fun o ↦ (L.valid.2.2 o).1) L.ne
  obtain ⟨B,hB⟩ := L.bottom
  have hu := after_in L hk ho ha hB
  have H : End p w B [i] := ⟨L.valid,L.top,hB⟩
  have hg := hc.prefix H hx hz hu
  have h₁ := after_strong L ha hz
  have he : n = j := by
    by_contra he
    exact hs.not_ge ((mul_le_mul h₁ (hb n he) (hx _).le (height_nn hz _)).trans hg)
  subst n
  exact ⟨near_end L ha ht,hn,hm⟩

end Strand

end Hinge

end Prism
end PMix.Fixed
