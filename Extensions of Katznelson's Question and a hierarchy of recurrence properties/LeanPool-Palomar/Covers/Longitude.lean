module
public import Covers.Atlas

/-! The longitude fibers of a nontrivial affine test have at most two points. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Charts
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Eleven

theorem circle_inj : Injective (ch 1) := by
  intro x y h
  apply AddCircle.injective_toCircle one_ne_zero
  exact Subtype.ext (by simpa only [ch,one_smul] using h)

theorem line {a : ℂ} (ha : a ≠ 0) (c : ℝ) :
    {t : Torus | (a * ch 1 t).re = c}.Finite := by
  let f : Torus → ℂ := fun t => a * ch 1 t
  have hi : Injective f := fun _ _ h => circle_inj (mul_left_cancel₀ ha h)
  let A := {t : Torus | (f t).re = c}
  rcases A.eq_empty_or_nonempty with h|⟨s,hs⟩
  · exact show A.Finite from h.symm ▸ finite_empty
  have e : (f s).re = c := hs
  have nn (t : Torus) : (f t).re^2 + (f t).im^2 = ‖a‖^2 := by
    rw [sq (f t).re,sq (f t).im,← Complex.normSq_apply,← Complex.sq_norm]
    simp [f]
  apply ((Set.finite_singleton (star (f s))).insert (f s)).preimage hi.injOn |>.subset
  intro t ht
  have h : (f t).re = c := ht
  have k : (f t).im^2 = (f s).im^2 := by
    have e₁ := nn t
    have e₂ := nn s
    rw [h] at e₁
    rw [e] at e₂
    linarith
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp k).imp (fun hh => Complex.ext (h.trans e.symm) hh)
    (fun hh => Complex.ext (by simpa using h.trans e.symm) (by simpa using hh))

theorem linear_ae {p q : ℝ} (hp : p ≠ 0 ∨ q ≠ 0) (c : ℝ) :
    {t : Torus | p * (ch 1 t).re + q * (ch 1 t).im = c}.Finite := by
  let a : ℂ := ⟨p,-q⟩
  have ha : a ≠ 0 := by
    intro h
    exact hp.elim (fun hn => hn (congrArg Complex.re h)) (fun hn =>
      hn (neg_eq_zero.mp (congrArg Complex.im h)))
  apply (line ha c).subset
  intro t ht
  change p * (ch 1 t).re + q * (ch 1 t).im = c at ht
  change (a * ch 1 t).re = c
  simpa [Complex.mul_re,a] using ht

end Katznelson.Eleven.Charts
end
