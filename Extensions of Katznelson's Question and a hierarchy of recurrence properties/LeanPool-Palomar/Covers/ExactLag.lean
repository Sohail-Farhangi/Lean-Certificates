module
public import Covers.DetailedCarry

/-! Lower ranks at a lag: all three digits, interpolation weights, labels and mask residues agree exactly. -/
@[expose] public section
noncomputable section
namespace Katznelson.FourCopies

variable {v Q F D b n n' : ℤ} {ε : ℝ}

/-- The quotient shifts by b. Its parity and the residues at every
mask with order dividing b are unchanged. -/
theorem quiet_lag (ramp : Ramp F ε)
    (hD : 0 < D) (hv : 0 < v) (hQ : 0 < Q) (hF : 0 < F)
    (hb : 2 ∣ b) (hz : n' = n + D*(v*(Q*(F*b)))) :
    let z := n/D
    let z' := n'/D
    lo v z' = lo v z ∧ mid v Q z' = mid v Q z ∧ slot v Q F z' = slot v Q F z ∧
    above v Q F z' = above v Q F z + b ∧
    (∀ i j, wt ramp v Q z' i j = wt ramp v Q z i j) ∧
    (∀ j q, q ∣ b → q ∣ tag (above v Q F z') j - tag (above v Q F z) j) := by
  have hx : n'/D = n/D + v*(Q*(F*b)) := by rw [hz,Int.add_mul_ediv_left _ _ hD.ne']
  have hw : lo v (n'/D) = lo v (n/D) := by unfold lo; rw [hx,Int.add_mul_emod_self_left]
  have hi : mid v Q (n'/D) = mid v Q (n/D) := by
    unfold mid
    rw [hx,Int.add_mul_ediv_left _ _ hv.ne',Int.add_mul_emod_self_left]
  have hd : slot v Q F (n'/D) = slot v Q F (n/D) := by
    unfold slot
    rw [hx,Int.add_mul_ediv_left _ _ hv.ne',Int.add_mul_ediv_left _ _ hQ.ne',
      Int.add_mul_emod_self_left]
  have he : above v Q F (n'/D) = above v Q F (n/D) + b := by
    unfold above
    rw [hx,Int.add_mul_ediv_left _ _ hv.ne',Int.add_mul_ediv_left _ _ hQ.ne',
      Int.add_mul_ediv_left _ _ hF.ne']
  have hs (j : ℤ) : pick (above v Q F (n'/D)) j = pick (above v Q F (n/D)) j := by
    unfold pick
    omega
  refine ⟨hw,hi,hd,he,?_,?_⟩
  · intro i j
    unfold wt
    rw [hw,hi,hd,hs]
  intro j q hq
  unfold tag
  rw [hs,he,show ∀ x y : ℤ, x+b+y-(x+y) = b from fun x y => by ring]
  exact hq

end Katznelson.FourCopies
end
