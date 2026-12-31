module

public import PCoeff.CordSegment
public import PCoeff.CordPivot

/-! # Accounting for a full complementary suffix -/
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

namespace Cord
variable {g h m n : Fin k} {D E W A₁ A₂ : List (Fin k)}
variable {d₀ d₁ : Fin k → Fin k → Prop}


theorem block (hp : p.Valid) (hb : p.bottom = B++w::C)
    (hj : j ∈ C) (hd : Path (After p.bottom) j (j::D) m) :
    ∃ A E, C = A++(j::D)++m::E := by
  obtain ⟨A,W,rfl,_⟩ := List.eq_append_cons_of_mem hj
  have ht : p.bottom = (B++[w]++A)++j::W := by simp [hb]
  obtain ⟨Y,hy⟩ := hd.through hp.2.1 (fun a ↦ (hp.2.2 a).2) ht
  refine ⟨A,Y,?_⟩
  suffices hg : (B++[w])++(A++j::W) = (B++[w])++(A++(j::D)++m::Y) from
    List.append_cancel_left hg
  simpa using hb.symm.trans hy

theorem balance (hh : (U++V).Perm (A++U++m::E)) (x : Fin k → ℝ) :
    spanLen V x = spanLen ((m::E)++A) x := by
  have ht : spanLen (U++V) x = spanLen (A++U++m::E) x := (hh.map x).sum_eq
  simp only [spanLen_append] at ht
  rw [spanLen_append]
  linarith only [ht]

end Cord

end Strand

end Hinge

end Prism
end PMix.Fixed
