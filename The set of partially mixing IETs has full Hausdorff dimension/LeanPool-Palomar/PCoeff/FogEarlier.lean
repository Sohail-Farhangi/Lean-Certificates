module

public import PCoeff.FogLocate

/-! # The primitive score can be tested at any intermediate cut -/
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

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

open Dock Return PMix.Marker Radial
variable {R : ℝ} {E J : List (Arrow (Fin k))} {H : Block p E J 1}


theorem earlier (h : Walk p M r) (ha : Walk r l q) (hp : p.Valid) (hf : Start p)
    (hw : Widths M x Y) (hb : Widths l Y X) (hj : q.jump X w = -d)
    (hd : 0 < d) (hl : 2*d < X w)
    (hz : product ℝ M *ᵥ z ∈ cone p) :
    value p x (product ℝ M *ᵥ z) (pole (M++l) w) (-d) ≤
      value r Y z (pole l w) (-d) := by
  induction h generalizing x with
  | nil =>
    rw [hw.2,List.nil_append,show product ℝ ([] : List (Arrow (Fin k))) = 1 by rfl,one_mulVec]
  | @cons p r₀ r e M he h ih =>
    obtain ⟨y,hs,hw⟩ := hw
    have hf' : Start r₀ := hf.after (.cons he (.nil _))
    rw [show product ℝ (e::M) = e.matrix ℝ * product ℝ M by rfl,← mulVec_mulVec] at hz ⊢
    have hi := ih ha (he.valid hp) hf' hw (cone_step (signed he hp _) hz)
    have hy : Widths (M++l) y X := by
      apply (h.append ha).width_iff.mpr
      rw [product_append,← mulVec_mulVec,← (ha.width_iff.mp hb).2,← (h.width_iff.mp hw).2]
      exact ⟨(ha.width_iff.mp hb).1,rfl⟩
    exact (Thread.score_step he (h.append ha) hp hf hs hy hj hd hl hz).trans hi

end Strand

end Hinge

end Prism
end PMix.Fixed
