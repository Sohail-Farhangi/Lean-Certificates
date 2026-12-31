module

public import PCoeff.CordTrim

/-! # No cycle can traverse exactly the terminal suffix -/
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


theorem barred (k N : ℕ) : Barred k N := by
  induction N with
  | zero =>
    intro p w j m B C D U _ _ _ hu
    omega
  | succ N ih =>
    intro p w j m B C D U hs L hc hu hd he
    rcases he.pureOrSplit with ht|⟨V,g,h,W,rfl,hv,hg,hw⟩
    · exact finish hs L hc hd ht
    cases hv with
    | stop =>
      refine ih p w j h B C (D++[m]) W hs L ?_ ?_ (hd.join (.step hg (.stop _)))
        (hw.change fun _ _ _ ↦ Or.inl)
      · simpa using hc
      simp at hu
      omega
    | @step m o g V hh hv =>
      rcases hh with hh|hh
      · refine trim ih hs L hc ?_ hd hh hv hg hw
        simp only [List.length_append,List.length_cons] at hu
        omega
      refine ih p w j o B C (D++[m]) (V++g::W) hs L ?_ ?_
        (hd.join (.step hh (.stop _))) (hv.join (.step (.inr hg) (hw.change fun _ _ _ ↦ Or.inl)))
      · simpa using hc
      simp only [List.length_cons,List.length_append] at hu ⊢
      omega

end Cord

end Strand

end Hinge

end Prism
end PMix.Fixed
