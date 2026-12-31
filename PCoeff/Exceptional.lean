module

public import PCoeff.PositiveCut
public import PCoeff.MissedDimension
public import PCoeff.Reenter

/-! # A common exceptional set closed under finite histories -/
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


def exceptional (r : Rows (Fin k)) (A J : List (Arrow (Fin k))) : Set (Space k) :=
  ⋃ p, ⋃ _ : Reach r p, reenter (Speed.missed p r (J++A++J))

include C in
theorem Cut.ex_dim :
    ∃ δ : ℝ, 0 < δ ∧ δ < ambient k ∧
      dimH (exceptional r A J) ≤ ENNReal.ofReal (ambient k - δ) := by
  have : Countable (Rows (Fin k)) := by
    refine Function.Injective.countable (f:=fun s ↦ (s.top,s.bottom)) ?_
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    simpa using h
  obtain ⟨N,H⟩ := C.access
  obtain ⟨δ,h,h',he⟩ := Speed.missed_dimension C.rank H
    ((C.right.append C.left).append C.right)
  refine ⟨δ,h,h',?_⟩
  unfold exceptional
  simp_rw [dimH_iUnion]
  exact iSup₂_le fun p hp ↦ (reenter_dim _).trans (he p hp)

theorem projected {q : Rows (Fin k)} (h : Walk p l q) (hx : x ∈ simplex k)
    {s : Set (Space k)} (hs : x ∈ s) :
    project (product ℝ l) x ∈ reenter s := by
  have he : realMat (product ℤ l) = product ℝ l := Matrix.ext (cast_product _)
  refine reenter_mem (product ℤ l) hs ?_ ?_
  · rw [he]
    exact (mass_pos h.positiveColumns.col hx).ne'
  rw [he]

theorem returns {q : Rows (Fin k)} (h : Walk p l q) (hp : Reach r q)
    (hx : x ∈ simplex k) (hy : project (product ℝ l) x ∉ exceptional r A J) :
    x ∈ seen r (J++A++J) q := by
  by_contra he
  exact hy (mem_iUnion₂.mpr ⟨q,hp,projected h hx ⟨hx,he⟩⟩)

end Return

end PMix.Fixed
