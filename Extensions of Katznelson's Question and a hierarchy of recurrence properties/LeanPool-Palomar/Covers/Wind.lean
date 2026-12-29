module
public import Revision.Recorder
public import Covers.Roots
public import Katznelson.SphereReset

/-! Re-encoding a period-twenty row to retain the unit gap of the older construction. -/
@[expose] public section
noncomputable section
namespace Katznelson.ZeroCase.Clock
open Finset Set TopologicalSpace Filter Topology Spin Sphere CompactGrid MeasureTheory
open Sampler ShortCover

theorem winding (m : ℕ) :
    ∃ p : C(Spin,Spin), ∀ a : Torus, ∀ x : Spin,
      p (rot a * x) = rot (m • a) * p x := by
  have hc : Continuous (chart.wind m) :=
    flatten_cont.comp (continuous_fst.prodMk
      ((continuous_snd.fst.nsmul m).prodMk (continuous_snd.snd.nsmul m)))
  have hh (x y : Params) (h : flatten x = flatten y) : chart.wind m x = chart.wind m y := by
    have hs := flatten_fiber x y h
    unfold Surface.wind
    by_cases hx : x.1 = 0
    · rw [← hs.1,hx,hs.2.1 (by rw [hx]; exact zero_ne_one)]
      exact chart.left _ _ _
    by_cases hy : x.1 = 1
    · rw [← hs.1,hy,hs.2.2 hx]
      exact chart.right _ _ _
    rw [show x = y from Prod.ext hs.1 (Prod.ext (hs.2.1 hy) (hs.2.2 hx))]

  obtain ⟨g,hg,he⟩ := compact_descent flatten_cont flatten_onto hc hh
  refine ⟨⟨g,hg⟩,fun a q => ?_⟩
  obtain ⟨x,rfl⟩ := flatten_onto q
  change g _ = _ * g _
  rw [← flatten_shift,he,he]
  let y : Params := (x.1,m • x.2.1,m • x.2.2)
  change chart.q x.1 (m • (a+x.2.1)) (m • (a+x.2.2)) = _
  rw [smul_add,smul_add]
  exact flatten_shift _ y

theorem ch_mult (n : ℕ) : ch 1 (n • root 20) = E^n := by
  rw [E,← ch_nat,ch,ch,natCast_zsmul,one_smul]

theorem gap (y : Spin) : 1 < dist (rot ((9:ℕ) • root 20) * y) y := by
  let a := (9:ℕ) • root 20
  have hz : Spin.z (rot a) = E^9 := by
    simpa only [a,mul_one,ch_mult,show Spin.z 1 = 1 by rfl] using z_rot a 1
  have e := FiniteRotation.spin_right (rot a) 1 y
  rw [one_mul] at e
  rw [e,Paper.coords_metric,hz,show Spin.z 1 = 1 by rfl,← Complex.normSq_eq_norm_sq]
  apply Real.lt_sqrt_of_sq_lt
  rw [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
  nlinarith [re_neg (n:=9) (by decide) (by decide),sq_nonneg (E^9).im,
    sq_nonneg ‖w (rot a) - w 1‖]

end Katznelson.ZeroCase.Clock
end
