module
public import Covers.Radix

/-! Parity-indexed four-copy comparisons for arbitrary signed inputs, including both boundary cases. -/
@[expose] public section
noncomputable section
namespace Katznelson.FourCopies

variable {ε : ℝ} {F : ℤ}

def tag (z i : ℤ) := z + pick z i
def wt (r : Ramp F ε) (v Q z i j : ℤ) :=
  mass ((lo v z : ℝ)/v) (pick (mid v Q z) i) *
  mass (r.ψ (slot v Q F z)) (pick (above v Q F z) j)

variable {v Q z z' a e b : ℤ}

def Matched (r : Ramp F ε) (v Q z z' e b i j : ℤ) : Prop :=
  |wt r v Q z i j - wt r v Q z' i j| ≤ 2*ε ∧
    ((Q ∣ tag (mid v Q z') i - (tag (mid v Q z) i + e)) ∧
      tag (above v Q F z') j = tag (above v Q F z) j + b ∨
      wt r v Q z i j ≤ ε ∧ wt r v Q z' i j ≤ ε)

theorem comparison (r : Ramp F ε) (hp : 0 ≤ ε) (hv : 0 < v)
    (hF : 0 < F) (ha : ((|a|:ℤ):ℝ)/v ≤ ε)
    (he : 2 ∣ e) (hb : 2 ∣ b) (hq : 2 ∣ Q)
    (m : Update v Q F z z' a e b) (i j : ℤ) : Matched r v Q z z' e b i j := by
  have ha' := linear_weight hv (Int.emod_nonneg z hv.ne') (Int.emod_lt_of_pos z hv)
    (Int.emod_nonneg z' hv.ne') (Int.emod_lt_of_pos z' hv) m.low m.w ha
  have hl := r.cyclic hp
    (Int.emod_nonneg (z/v/Q) hF.ne') (Int.emod_lt_of_pos (z/v/Q) hF)
    (Int.emod_nonneg (z'/v/Q) hF.ne') (Int.emod_lt_of_pos (z'/v/Q) hF)
    m.middle m.high m.d
  obtain ⟨hs,hm⟩ := combine ha' hl (pick_corner _ i) (pick_corner _ i)
    (pick_corner _ j) (pick_corner _ j) (aligned m.ξ he hq i) (lifted m.n hb j)
  refine ⟨hs,?_⟩
  rcases hm with ⟨h₁,h₂⟩|h
  · left
    unfold tag
    rw [h₁,h₂]
    constructor
    · refine ⟨-m.j,?_⟩
      rw [mul_neg]
      have hg := m.ξ
      omega
    · have hu := m.n
      omega
  exact Or.inr h

end Katznelson.FourCopies
end
