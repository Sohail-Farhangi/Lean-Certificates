module

public import PCoeff.DescentLicense
public import PCoeff.EdgeScale

/-! # Every successful primitive comparison pays for all intervening moves -/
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

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

namespace Descent
variable {S : Finset (Fin k)} {R : Rows (Fin k) → (Fin k → ℝ) → Prop}

theorem paid (h : Walk p l q) (hp : p.Valid) (hf : Start p)
    (hw : Widths l x X) (hj : q.jump X w = -d) (hd : 0 < d) (hl : 2*d < X w)
    (hx : Licensed d u p x (product ℝ l *ᵥ z))
    (hv : height p (product ℝ l *ᵥ z) ⬝ᵥ x -
      value p x (product ℝ l *ᵥ z) (pole l w) (-d) ≤ u) :
    Licensed d u q X z := by
  induction h generalizing x with
  | nil =>
    rw [hw.2,show product ℝ ([] : List (Arrow (Fin k))) = 1 by rfl,one_mulVec] at hx
    exact hx
  | @cons p r q e l he h ih =>
    obtain ⟨Y,hs,hw⟩ := hw
    have hh : Walk p [e] r := .cons he (.nil _)
    let Z := product ℝ l *ᵥ z
    have ha := transport_area hh hp Y (product ℝ [e] *ᵥ Z)
    rw [cancel' hh,show product ℝ [e] = e.matrix ℝ by simp [product],
      ← (he.width_iff.mp hs).2] at ha
    rw [show product ℝ (e::l) = e.matrix ℝ * product ℝ l by rfl,← mulVec_mulVec] at hx hv
    rw [ha] at hv
    have hz := hx.data.2
    refine ih (he.valid hp) (hf.after hh) hw hj ?_ ?_
    · refine Licensed.add ?_ he (fun ht ↦
        (growth he h hp hf hs hw hj hd hl hz ht).trans hv)
      rwa [← (he.width_iff.mp hs).2]
    exact (sub_le_sub_left (Thread.score_step he h hp hf hs hw hj hd hl hz) _).trans hv

end Descent

end Strand

end Hinge

end Prism
end PMix.Fixed
