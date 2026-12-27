module
public import Revision.XDKArc
public import Revision.XDKEvents

/-! First order: a nonconstant irrational linear character is a bounded coboundary. -/
@[expose] public section
noncomputable section
namespace Katznelson.Steps.Bands
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace ComplexConjugate
open Lifting.Averaging Lifting.Averaging.Walsh Lifting.Averaging.Weight

open Polynomial Lifting
theorem character_mean (B : Run) {f : ℤ → ℂ} {z : ℂ} (hz : z ≠ 1)
    (hf : ∀ n, ‖f n‖ = 1) (h : ∀ n, f (n+1) = z*f n) :
    (law B).E (fun n => (f n).re) = 0 := by
  let g (n : ℤ) := (f n / (z-1)).re
  have hg (n) : |g n| ≤ 1/‖z-1‖ :=
    (Complex.abs_re_le_norm _).trans_eq (by rw [norm_div,hf])
  have hm : Bnd g := ⟨_,hg⟩
  have ht : Bnd (fun n => g (n+1)) := ⟨_,fun _ => hg _⟩
  have hi := invariance B hm 1
  rw [Nat.cast_one] at hi
  have he : (fun n => (f n).re) = fun n => g (n+1) - g n := by
    ext n
    have hv := sub_ne_zero.mpr hz
    dsimp [g]
    rw [← Complex.sub_re,← sub_div,h,show z*f n - f n = f n*(z-1) by ring,mul_div_cancel_right₀ _ hv]
  rw [he,(law B).sub ht hm,hi,sub_self]

variable (Z : Process) (B : Run) (A : ℕ → Set Z.Y)
theorem first {α : ℝ} (ha : Irrational α) {p : Polynomial ℤ} (hp : p.natDegree = 1) :
    (law B).E (fun n => Z.μ.real (hits Z 0 A n) * (beat α p n).re) = 0 := by
  have hc : p.coeff 1 ≠ 0 := by
    rw [← hp]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega : 0 < p.natDegree))
  have hx (n : ℤ) : hits Z 0 A n = A 0 := by ext; simp [hits,Z.zero]
  have hq (n : ℤ) : beat α p (n+1) = e ((↑(p.coeff 1):ℝ)*α) * beat α p n := by
    have he := linear_step p hp.le (n+1) n
    rw [add_sub_cancel_left,mul_one] at he
    rw [beat,beat,← add_e,← add_mul,sub_eq_iff_eq_add.mp he,Int.cast_add]
  have hu (n : ℤ) : ‖beat α p n‖ = 1 := unit_e _
  have hv : Bnd (fun n => (beat α p n).re) :=
    ⟨1,fun n => (Complex.abs_re_le_norm _).trans_eq (hu n)⟩
  simp only [hx]
  rw [(law B).scale hv,character_mean B (irrat_e (ha.intCast_mul hc)) hu hq,mul_zero]

end Katznelson.Steps.Bands
end
