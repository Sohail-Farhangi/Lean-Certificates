module

public import PCoeff.CycleRoll

/-! # A full bottom cycle subtracts the negative terminal component once -/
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

namespace Descent
variable {S : Finset (Fin k)} {R : Rows (Fin k) → (Fin k → ℝ) → Prop}

namespace Cycle
open Wheel
variable {P Q J : List (Fin k)}


theorem Live.full (h : Live S q z) (hn : S.Nonempty)
    (ha : q.top = A ++ i::(J++[w])) (hb : q.bottom = B++[w,i])
    (hj : ∀ m ∈ J, m ∈ S) (hs : 0 < ∑ m, z m) (hz : spanLen J z = 0) :
    ∃ v, Live S q v ∧ v i = z i + z w ∧ (∀ o, o ≠ i → v o = z o) ∧
      (∑ m, v m) = (∑ m, z m) + z w := by
  obtain ⟨v,hv,hi,ho,ht,hp⟩ := h.roll hn (A:=A) (J:=J) (Q:=[]) (P:=[]) (by simpa using ha) hb hj hs
  simp only [List.nil_append] at hv
  obtain ⟨y,hy,hi',ho',ht'⟩ := hv.bottom hn rfl rfl hp
  have hw : w ≠ i := (no_repeat (A:=B) (B:=[]) (by rw [← hb]; exact h.1.data.1.2.1)).1
  have hq : q = ⟨A++i::(J++[w]),B++[w,i]⟩ := by cases q; simp_all
  refine ⟨y,?_,?_,fun o he ↦ (ho' _ he).trans (ho _ he),?_⟩
  · rwa [hq]
  · rw [hi',hi,hz,add_zero,ho _ hw]
  rw [ht',ht,hz,add_zero,ho _ hw]

end Cycle

end Descent

end Strand

end Hinge

end Prism
end PMix.Fixed
