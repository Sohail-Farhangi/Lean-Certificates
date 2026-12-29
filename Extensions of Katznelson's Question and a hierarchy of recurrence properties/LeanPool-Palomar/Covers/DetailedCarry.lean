module
public import Covers.LowPhase
public import Covers.MatchFour

/-! Numerical carry comparison of Lemma 25.1, at a general rank and all four parity indices. -/
@[expose] public section
noncomputable section
namespace Katznelson.FourCopies

variable {v Q F m D a e b r n n' : ℤ} {ε : ℝ}

/-- D is the incoming place value. The signed lower part r has size ≤ D.
Motions above this rank have already been combined into the even quotient
increment b. The target phase is written in turns. The labels are matched
before projection to every divisor of Q or to any given quotient mask. -/
theorem lemma25_1 (ramp : Ramp F ε) (hp : 0 ≤ ε) (hD : 0 < D)
    (hv : 0 < v) (hQ : 0 < Q) (hF : 0 < F) (hm : 0 < m) (hd : m ∣ v)
    (ha : |a|+1 ≤ v) (he : |e|+1 ≤ Q) (hr : |r| ≤ D)
    (he' : 2 ∣ e) (hb : 2 ∣ b) (hq : 2 ∣ Q)
    (ht : ((|a|+1:ℤ):ℝ)/v ≤ ε)
    (hz : n' = n + (r + D*(a + v*(e + Q*(F*b))))) :
    let z := n/D
    let z' := n'/D
    dist (phase m (lo v z')) (phase m (lo v z) + phase m a) ≤ 1/(m:ℝ) ∧
    (∃ j : ℤ, |j| ≤ 1 ∧ F ∣ slot v Q F z' - (slot v Q F z + j)) ∧
    ∀ i j : ℤ, Matched ramp v Q z z' e b i j := by
  obtain ⟨c,hc,_,hu⟩ := digit_step n r (a+v*(e+Q*(F*b))) D hD hr
  have hx : n'/D = n/D + (a+c+v*(e+Q*(F*b))) := by
    rw [hz,hu]
    ring
  have hle : |a+c| ≤ |a|+1 := (abs_add_le _ _).trans
    (add_le_add_right (abs_le.mpr hc) _)
  obtain ⟨u⟩ := update hv hQ hF (hle.trans ha) he hx
  have wt : ((|a+c|:ℤ):ℝ)/v ≤ ε :=
    le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hle) (by positivity)) ht
  refine ⟨low_phase hm hd u.w hc,⟨u.j,abs_le.mpr u.middle,-u.l,?_⟩,
    comparison ramp hp hv hF wt he' hb hq u⟩
  rw [mul_neg]
  have := u.d
  omega

end Katznelson.FourCopies
end
