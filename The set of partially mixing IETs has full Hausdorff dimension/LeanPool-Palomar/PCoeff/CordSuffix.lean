module

public import PCoeff.CordSwap

/-! # The additional letter and the two complementary suffixes -/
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

open Defect.Riding Defect.Riding.Ports


theorem suffix_vectors (hp : p.Valid) (ht : p.top = A++j::E)
    (hb : p.bottom = B++j::D) (hu : vector U = height p (point j)) :
    (U++D).Perm E := by
  have he : vector p.top = vector p.bottom := by
    apply read_eq
    intro x
    rw [← span_vector,← span_vector,spanLen_full hp.1 (fun a ↦ (hp.2.2 a).1),
      spanLen_full hp.2.1 (fun a ↦ (hp.2.2 a).2)]
  rw [ht,hb,append_vector,append_vector,cons_vector j E,cons_vector j D] at he
  have ht' : left p j = vector A := by unfold left; rw [ht,rowPrior (ht ▸ hp.1)]
  have hb' : right p j = vector B := by unfold right; rw [hb,rowPrior (hb ▸ hp.2.1)]
  apply perm_of
  rw [append_vector,hu,← switch hp,ht',hb']
  calc
    _ = (vector B + (vector [j] + vector D)) - vector A - vector [j] := by abel
    _ = _ := by rw [← he]; abel

end Cord

end Strand

end Hinge

end Prism
end PMix.Fixed
