module

public import PCoeff.Travel

/-! # The coordinate at every cut belongs to every prefix cylinder -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Return
open PMix.Rauzy Pressure Matrix Finset Real
open scoped Matrix
variable {k N n m : ℕ} {r p : Rows (Fin k)} {A J l v : List (Arrow (Fin k))}

variable (C : Cut r A J)

open Radial Radial.Upper PMix.SectionMap
variable {x y z : Space k}


def tile (w : Block r A J n) : Set (Space k) := slice (spell w ++ J)

variable {ξ : ℕ → Gaps r A J} {X : ℕ → Space k}

theorem spell_succ (ξ : ℕ → Gaps r A J) (j n : ℕ) :
    spell (tail ξ j (n+1)) = Rauzy.segment A J (ξ j).val ++ spell (tail ξ (j+1) n) := by
  have he : (fun i : Fin n ↦ tail ξ j (n+1) i.succ) = tail ξ (j+1) n := by
    funext i
    simp only [tail,Fin.val_succ]
    congr 1
    omega
  simp only [spell,List.ofFn_succ,he,Rauzy.expand,List.flatMap_cons]
  simp [tail]

include C

theorem Travel.read (h : Travel r A J ξ X) (j n : ℕ) :
    project (product ℝ (spell (tail ξ j n))) (X (j+n)) = X j := by
  induction n generalizing j with
  | zero =>
    simp [spell_nil,product,project,SectionMap.mass,(h.1 j).2.2]
  | succ n ih =>
    rw [spell_succ,product_append,← (C.loop (tail ξ (j+1) n)).positiveColumns.compose
      (h.1 (j+(n+1))).2,show j+(n+1)=j+1+n by omega,ih]
    exact h.2 _

theorem Travel.inside (h : Travel r A J ξ X) (j n : ℕ) :
    X j ∈ tile (tail ξ j n) := by
  have : NeZero k := C.ne
  rw [tile,← (C.loop _).slice_project C.right]
  exact ⟨_,h.1 _,h.read C j n⟩

end Return

end PMix.Fixed
