module

public import PCoeff.CoilCore

/-! # The unit-mass convention on the effective reversal -/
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

variable {a b c d e : Fin k} {C D E F : List (Fin k)}


namespace Coil
variable {P Q X Y L R M N : List (Fin k)}

variable {n m : ℕ} {J K P₁ P₂ Q₁ Q₂ : List (Fin k)}

open PMix.Fixed.RankBand.Relay.Loft.Reflected
variable {v : Fin k → ℝ}

open PMix.Fixed.RankBand.Relay PMix.Window


theorem Spine.scale (h : Spine p L) (hp : Axis p a b X Y) :
    ∃ i, Loft.Two p i ∧ ∀ v, height p v = 0 → position p.top v i = ∑ j, v j := by
  have hc := hp.1.1
  have ho := (hp.1.2.2 a).1
  have he : p.top = (a::X)++[b] := hp.2.2.1
  rw [he] at hc ho
  obtain ⟨i,hi⟩ := next_pos hc ho hp.2.1
  have ht v (hv : height p v = 0) : position p.top v i = ∑ j, v j := by
    have h₁ := hi v
    rw [← he] at h₁
    rw [h₁,(axis_mass hp hv).1]
    simp [hp.2.2.1,position]
  refine ⟨i,?_,ht⟩
  intro v hv j
  rw [ht v hv]
  exact h.tones hp.1 hv j

theorem Spine.square (h : Spine p L) (hp : p.Valid) (hv : height p v = 0)
    (hu : |∑ i, v i| = 1) (hi : i ∈ L) : v i * v i = 1 := by
  have hh := h.step hp hv hi
  rcases h.tones hp hv i with he|he
  · rw [he,zero_add,add_zero] at hh
    rw [hh,← sq,← sq_abs,hu,one_pow]
  have hg : v i = -(∑ i, v i) := by linarith only [he,hh]
  rw [hg,neg_mul_neg,← sq,← sq_abs,hu,one_pow]

end Coil
end Hinge
end Prism
end PMix.Fixed
