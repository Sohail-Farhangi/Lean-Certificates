module

public import PCoeff.CordFinish
public import PCoeff.CordSlide

/-! # Bookkeeping for the two displaced letters -/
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


theorem resort (h : ((j::D)++m::(U++[i])).Perm C) :
    (i::j::m::(D++U)).Perm C := by
  have hh : (i::((j::D)++m::U)).Perm C := by
    simpa using (List.perm_append_comm (l₁:=[i]) (l₂:=(j::D)++m::U)).trans (by simpa using h)
  exact (List.Perm.cons i (List.Perm.cons j (List.perm_middle.symm))).trans hh

theorem resort' (h : (i::j::m::(D++U)).Perm C) :
    ((i::D)++m::j::U).Perm C := by
  apply List.Perm.trans _ h
  apply List.Perm.cons
  exact List.perm_middle.trans ((List.Perm.cons m List.perm_middle).trans (.swap ..))

theorem tail_nodup (L : End p w B C) : C.Nodup := by
  have ht := L.valid.2.1
  rw [L.bottom] at ht
  exact (List.nodup_cons.mp (List.nodup_append'.mp ht).2.1).2

end Cord

end Strand

end Hinge

end Prism
end PMix.Fixed
