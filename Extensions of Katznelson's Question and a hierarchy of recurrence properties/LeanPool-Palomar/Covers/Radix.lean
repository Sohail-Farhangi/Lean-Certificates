module
public import Covers.PickCorner
public import Covers.FourWeights

/-! The three signed digits at a rank and the incoming and outgoing integer carries. -/
@[expose] public section
noncomputable section
namespace Katznelson.FourCopies

variable (v Q F : ℤ)
def lo (z : ℤ) : ℤ := z % v
def mid (z : ℤ) : ℤ := (z / v) % Q
def slot (z : ℤ) : ℤ := (z / v / Q) % F
def above (z : ℤ) : ℤ := z / v / Q / F

structure Update (z z' a e b : ℤ) where
  k : ℤ
  j : ℤ
  l : ℤ
  low : -1 ≤ k ∧ k ≤ 1
  middle : -1 ≤ j ∧ j ≤ 1
  high : -1 ≤ l ∧ l ≤ 1
  w : lo v z' = lo v z + a - v*k
  ξ : mid v Q z' = mid v Q z + (e+k) - Q*j
  d : slot v Q F z' = slot v Q F z + j - F*l
  n : above v Q F z' = above v Q F z + (b+l)

variable {v Q F} {a e b z z' : ℤ}

theorem update (hv : 0 < v) (hQ : 0 < Q) (hF : 0 < F)
    (ha : |a| ≤ v) (he : |e|+1 ≤ Q)
    (hz : z' = z + (a + v*(e + Q*(F*b)))) : Nonempty (Update v Q F z z' a e b) := by
  obtain ⟨k,hk,hw,hx⟩ := digit_step z a (e+Q*(F*b)) v hv ha
  have heb : |e+k| ≤ Q := (abs_add_le _ _).trans
    ((add_le_add_right (abs_le.mpr hk) _).trans he)
  obtain ⟨j,hj,hξ,hy⟩ := digit_step (z/v) (e+k) (F*b) Q hQ heb
  obtain ⟨l,hl,hd,hn⟩ := digit_step (z/v/Q) j b F hF
    ((abs_le.mpr hj).trans (by omega))
  rw [show z/v + (e+Q*(F*b)) + k = z/v + ((e+k)+Q*(F*b)) by ring] at hx
  rw [show z/v/Q + F*b + j = z/v/Q + (j+F*b) by ring] at hy
  refine ⟨⟨k,j,l,hk,hj,hl,?_,?_,?_,?_⟩⟩
  · unfold lo
    rw [hz]
    exact hw
  · unfold mid
    rw [hz,hx]
    exact hξ
  · unfold slot
    rw [hz,hx,hy]
    exact hd
  unfold above
  rw [hz,hx,hy,hn,add_assoc]

end Katznelson.FourCopies
end
