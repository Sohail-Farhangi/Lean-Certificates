module

public import PCoeff.CordBarred

/-! # A mixed suffix loop is impossible -/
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


theorem noLoop (hs : Solitary p) (L : End p w B C) (hu : U.Perm C)
    (hn : U ≠ []) (h : Path (Along p) j U j) : False := by
  rcases h.pureOrSplit with ht|⟨V,g,l,W,rfl,hv,hg,hw⟩
  · cases U with
    | nil => contradiction
    | cons i D =>
      have he := ht.out.1
      subst i
      exact ht.different rfl
  have hh : ((g::W)++V).Perm C := List.perm_append_comm.trans hu
  exact barred k ((W++V).length+1) p w g l B C [] (W++V) hs L
    (by simpa using hh) (by omega) (.step hg (.stop _))
    ((hw.change (d₁:=Along p) (fun _ _ _ ↦ Or.inl)).join hv)

end Cord

end Strand

end Hinge

end Prism
end PMix.Fixed
