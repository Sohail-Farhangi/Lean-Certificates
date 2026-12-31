module

public import PCoeff.CordSplice
public import PCoeff.CordSplit

/-! # Shortening the last upper run until two lower runs merge -/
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


theorem trim {N : ℕ} (H : Barred k N) (hs : Solitary p) (L : End p w B C)
    (hc : ((j::D)++m::(U++g::W)).Perm C) (hu : U.length + W.length + 1 < N)
    (hd : Path (After p.bottom) j (j::D) m) (ha : After p.top m o)
    (hm : Path (Along p) o U g) (hg : After p.bottom g h)
    (hw : Path (After p.top) h W j) : False := by
  induction W using List.reverseRecOn generalizing p C U j o with
  | nil =>
    cases hw
    exact close (U:=m::U) H hs L hc (by simpa using hu) hd (.step (.inl ha) hm) hg
  | append_singleton W i ih =>
    obtain ⟨hw',hi⟩ := hw.atEnd
    have hl : ((j::D)++m::((U++g::W)++[i])).Perm C := by simpa using hc
    obtain ⟨q,F,hs',L',hc',hr,hd',ha',hh⟩ := splice hs L hl hd hi ha
    refine ih (U:=j::U) hs' L' hc' ?_ hd' ha' (.step (.inl hh) ?_) ?_ ?_
    · simp only [List.length_cons,List.length_append] at hu ⊢
      omega
    · exact hm.change fun _ h' ↦ hr.mixed _ (by simp [h'])
    · exact hr.bot g (by simp) h hg
    exact hw'.change fun _ h' ↦ hr.top _ (by simp [h'])

end Cord

end Strand

end Hinge

end Prism
end PMix.Fixed
