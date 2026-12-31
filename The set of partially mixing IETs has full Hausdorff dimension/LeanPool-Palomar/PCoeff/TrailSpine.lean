module

public import PCoeff.TrailMid
public import PCoeff.MistMissing

/-! # Two individual penalties at the fan opening -/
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

variable {R : ℝ}

variable {S : Finset (Fin k)}


theorem fan_sum (L : Fan p i j w) (z : Fin k → ℝ) :
    Suspend.up p z i + dn p z w = -z j := by
  have h := L.height_i z
  have ht := L.toLoop.link z
  rw [height_eq,dn] at h
  unfold tip at ht
  rw [dn]
  linarith

theorem Cheap.spine (hc : Cheap p w x z u) (L : Fan p i j w)
    (hx : ∀ m, 0 < x m) (hz : z ∈ cone p) :
    |z j| * x i ≤ u * (height p z ⬝ᵥ x) := by
  obtain ⟨B,hB⟩ := L.bottom
  have H : End p w B [i] := ⟨L.valid,L.top,hB⟩
  have hl : spanLen [i] x ≤ x w := by
    linarith only [hc.length H hx,hx w]
  have h := (two_le _ (burden_pos hz x w) L.ne).trans hc.2.2.2
  rw [H.after hx (by simp) hl,H.winner hx hl,show spanLen [i] x = x i by simp [spanLen],
    ← add_mul,fan_sum L] at h
  have hj := fan_sum L z
  rwa [abs_of_nonpos (show z j ≤ 0 by linarith [hz.1 i,hz.2 w])]

theorem fan_notch (L : Fan p i j w) (hi : m ≠ i) (hw : m ≠ w)
    (hc : Cheap p w x z u) (hx : ∀ m, 0 < x m) (hz : z ∈ cone p) :
    height p z m * x m ≤ u * (height p z ⬝ᵥ x) := by
  obtain ⟨B,hB⟩ := L.bottom
  have hm := (L.valid.2.2 m).2
  rw [hB] at hm
  exact hc.prefix ⟨L.valid,L.top,hB⟩ hx hz (by simpa [hi,hw] using hm)

end Strand

end Hinge

end Prism
end PMix.Fixed
