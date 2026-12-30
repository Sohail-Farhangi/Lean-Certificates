module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # The two-point inequality in Appendix A -/

@[expose] public section

noncomputable section

open Real Set

namespace Sharp

private theorem ratio_aux {q t : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (ht : 0 ≤ t) (ht' : t < 1) :
    (1 + q*t) * (1+t)^(-q) ≤ (1-q*t) * (1-t)^(-q) := by
  let G (x : ℝ) := q * (log (1+x) - log (1-x)) -
      (log (1 + q*x) - log (1-q*x))
  have der (x : ℝ) (hx : x ∈ Icc 0 t) :
      HasDerivAt G (q * (1 / (1+x) - (-1) / (1-x)) -
        (q / (1+q*x) - (-q) / (1-q*x))) x := by
    have a := hx.1
    have b := hx.2.trans_lt ht'
    have d : q*x < 1 := (mul_le_of_le_one_left a hq').trans_lt b
    have e := hasDerivAt_id' x
    have f := e.const_mul q
    have h := ((((e.const_add 1).log (by dsimp; positivity)).sub
      ((e.const_sub 1).log (by dsimp; linarith))).const_mul q).sub
      (((f.const_add 1).log (by dsimp; positivity)).sub
        ((f.const_sub 1).log (by dsimp; linarith)))
    simpa only [G, mul_one] using! h
  have inc : MonotoneOn G (Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (der x hx).continuousAt.continuousWithinAt)
      (fun x hx => (der x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x h
    have hx : x ∈ Icc 0 t := interior_subset h
    have a := hx.1
    have b := hx.2.trans_lt ht'
    have d : q*x < 1 := (mul_le_of_le_one_left a hq').trans_lt b
    rw [(der x hx).deriv]
    have e : 0 < 1 - x := by linarith
    have f : 0 < 1 - q*x := by linarith
    field_simp
    nlinarith [show 0 ≤ q * x^2 * (1-q^2) by
      have : 0 ≤ 1-q^2 := by nlinarith
      positivity]
  have h := inc (show (0:ℝ) ∈ Icc 0 t from ⟨le_rfl,ht⟩)
    (show t ∈ Icc 0 t from ⟨ht,le_rfl⟩) ht
  have a : 0 < 1-t := by linarith
  have b : 0 < 1-q*t := sub_pos.mpr ((mul_le_of_le_one_left ht hq').trans_lt ht')
  simp only [G, add_zero, sub_zero, mul_zero, log_one] at h
  rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul b.ne' (by positivity), log_rpow (by positivity), log_rpow a]
  linarith


/-- Appendix A, scalar estimate. The endpoint t=1 is included. -/
theorem scalar_bound {p t : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (((1+t)^p + (1-t)^p) / 2) ^ (2/p) ≤ 1 - (1-p)*t^2 := by
  let q := 1-p
  have hq : 0 ≤ q := sub_nonneg.mpr hp'
  have hq' : q < 1 := by dsimp [q]; linarith
  let f (x : ℝ) := ((1+x)^p + (1-x)^p)/2
  let g (x : ℝ) := 1 - q * x^2
  let F (x : ℝ) := log (f x) - p/2 * log (g x)
  have fp (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : 0 < f x := by
    have a := hx.1
    have b := sub_nonneg.mpr hx.2
    unfold f
    positivity
  have gp (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : 0 < g x := by
    have h : x^2 ≤ 1 := by nlinarith [hx.1,hx.2]
    exact sub_pos.mpr ((mul_le_of_le_one_right hq h).trans_lt hq')
  have der (x : ℝ) (hx : x ∈ interior (Icc (0:ℝ) 1)) :
      HasDerivAt F (((p*(1+x)^(p-1) + (-p)*(1-x)^(p-1))/2) / f x -
        p/2 * ((-(q*(2*x)))/g x)) x := by
    have ha := interior_subset hx
    rw [interior_Icc] at hx
    have a := hx.1
    have b := hx.2
    have e := hasDerivAt_id' x
    have ef : HasDerivAt f ((p*(1+x)^(p-1) + (-p)*(1-x)^(p-1))/2) x := by
      have h := (((e.const_add 1).rpow_const (p:=p) (.inl (by dsimp; positivity))).add
        ((e.const_sub 1).rpow_const (p:=p) (.inl (by dsimp; linarith)))).div_const 2
      simpa only [f, one_mul, neg_mul] using! h
    have eg : HasDerivAt g (-(q*(2*x))) x := by
      simpa [g] using (((e.pow 2).const_mul q).const_sub 1)
    exact (ef.log (fp x ha).ne').sub ((eg.log (gp x ha).ne').const_mul _)
  have cf : Continuous f := by
    have h : Continuous (fun u : ℝ => u^p) := continuous_rpow_const hp.le
    exact ((h.comp (continuous_const.add continuous_id')).add
      (h.comp (continuous_const.sub continuous_id'))).div_const _
  have cg : Continuous g := by unfold g; fun_prop
  have anti : AntitoneOn F (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x hx => ((cf.continuousAt.log (fp x hx).ne').sub
        ((cg.continuousAt.log (gp x hx).ne').const_mul _)).continuousWithinAt)
      (fun x hx => (der x hx).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(der x hx).deriv]
    have a := fp x (interior_subset hx)
    have b := gp x (interior_subset hx)
    rw [interior_Icc] at hx
    have h := ratio_aux hq hq'.le hx.1.le hx.2
    rw [show -q = p-1 by dsimp [q]; ring] at h
    have hpw (y : ℝ) (hy : 0 < y) : y^p = y^(p-1)*y := by
      rw [rpow_sub hy, rpow_one, div_mul_cancel₀ _ hy.ne']
    field_simp
    unfold f g
    rw [hpw (1+x) (by linarith [hx.1]), hpw (1-x) (by linarith [hx.2])]
    linarith [mul_le_mul_of_nonneg_left h hp.le]
  have ht1 : t ∈ Icc (0:ℝ) 1 := ⟨ht,ht'⟩
  have h := anti (left_mem_Icc.mpr zero_le_one) ht1 ht
  change f t ^ (2/p) ≤ g t
  rw [← log_le_log_iff (rpow_pos_of_pos (fp t ht1) _) (gp t ht1), log_rpow (fp t ht1)]
  simp only [F, show f 0 = 1 by simp [f], show g 0 = 1 by simp [g], log_one] at h
  field_simp
  linarith

end Sharp
