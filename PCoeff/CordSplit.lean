module

public import PCoeff.CordFinish
public import PCoeff.CordSlide

/-! # Separating the last lower edge of a mixed path -/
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


theorem Path.pureOrSplit (h : Path (Along p) m U j) :
    Path (After p.top) m U j ∨
      ∃ V g l W, U = V++g::W ∧ Path (Along p) m V g ∧
        After p.bottom g l ∧ Path (After p.top) l W j := by
  induction h with
  | stop => exact Or.inl (.stop _)
  | @step a b c U h _ ih =>
    rcases ih with ht|⟨V,g,l,W,rfl,hv,hg,hw⟩
    · rcases h with h|h
      · exact Or.inl (.step h ht)
      exact Or.inr ⟨[],a,b,U,rfl,.stop _,h,ht⟩
    exact Or.inr ⟨a::V,g,l,W,rfl,.step h hv,hg,hw⟩

def Barred (k N : ℕ) :=
  ∀ (p : Rows (Fin k)) (w j m : Fin k) (B C D U : List (Fin k)), Solitary p →
    End p w B C → ((j::D)++U).Perm C → U.length < N →
    Path (After p.bottom) j (j::D) m → Path (Along p) m U j → False

theorem close {n₀ : ℕ} (H : Barred k n₀) (hs : Solitary p) (L : End p w B C)
    (hc : ((j::D)++(U++[g])).Perm C) (hu : U.length < n₀)
    (hd : Path (After p.bottom) j (j::D) m)
    (ha : Path (Along p) m U g) (he : After p.bottom g j) : False := by
  refine H p w g m B C (j::D) U hs L ?_ hu (.step he hd) ha
  simpa using (List.perm_append_comm (l₁:=[g]) (l₂:=(j::D)++U)).trans
    (by simpa using hc)

end Cord

end Strand

end Hinge

end Prism
end PMix.Fixed
