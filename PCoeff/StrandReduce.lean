module

public import PCoeff.StrandPole
public import PCoeff.StrandSign

/-! # Unrestricted sign of the transported comparison -/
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


theorem reduce (h : Walk p l q) (hp : p.Valid) (hr : Start p)
    (hw : Widths l x X) (he : Ends q w i) (hz : ∀ j, 0 < height q z j)
    (hm : multiple q (undo l v) w) (hl : 2*|p.jump x ⬝ᵥ v| < X w) :
    |q.jump X w| ≤ |p.jump x ⬝ᵥ v| ∧
    good p x v (p.jump x ⬝ᵥ v) ⊆ good p x (pole l w) (q.jump X w) := by
  obtain ⟨c,hc,hv⟩ := column h hp hm
  have h₀ : height p v = height p (c • pole l w) := hv
  have hj := (measured hp h₀ x z).1
  rw [pole_jump h hp hw] at hj
  rw [hj,abs_mul,abs_of_pos (zero_lt_one.trans_le hc)] at hl
  rw [hj,abs_mul,abs_of_pos (zero_lt_one.trans_le hc),good_eq p x _ h₀]
  have hi := le_mul_of_one_le_left (abs_nonneg (q.jump X w)) hc
  refine ⟨hi,?_⟩
  obtain ⟨A,ha|ha⟩ := cases_ends he
  · have hd := negative (h.valid hp) ha (h.width_iff.mp hw).1 hz
    have hh := Thread.weaken h hp hr hw
      (show q.jump X w = -|q.jump X w| by rw [abs_of_neg hd,neg_neg])
      (abs_pos.mpr hd.ne) (Or.inl ha) hz hi hl (c:=c)
    rwa [abs_of_neg hd,neg_neg,mul_neg,neg_neg] at hh
  have hd := positive (h.valid hp) ha (h.width_iff.mp hw).1 hz
  simp only [abs_of_pos hd] at hi hl
  exact flip_good h hp hr hw rfl hd ha hz hi hl

end Strand

end Hinge

end Prism
end PMix.Fixed
