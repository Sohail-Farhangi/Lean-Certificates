module

public import PCoeff.StrandClip
public import PCoeff.ScoreCont

/-! # Continuity of the terminal burden -/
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
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}


theorem clip_cont (A B : List (Fin k)) (i j : Fin k) :
    Continuous (fun x : Fin k → ℝ ↦ share (piece A x i)ᶜ (piece B x j)) := by
  simp only [piece,clip]
  have a := Score.pos_cont A i
  have b := a.add (continuous_apply i)
  have c := Score.pos_cont B j
  have d := c.add (continuous_apply j)
  exact ((d.sub c).max continuous_const).sub
    (((b.min d).sub (a.max c)).max continuous_const)

theorem burden_cont (p : Rows (Fin k)) (w j : Fin k) :
    Continuous (fun a : (Fin k → ℝ) × (Fin k → ℝ) ↦ burden p w a.1 a.2 j) :=
  (((Score.pos_cont p.top j).comp continuous_snd).mul
    ((clip_cont p.top p.top w j).comp continuous_fst)).add
      (((Score.pos_cont p.bottom j).neg.comp continuous_snd).mul
        ((clip_cont p.top p.bottom w j).comp continuous_fst))

end Strand

end Hinge

end Prism
end PMix.Fixed
