module
public import Revision.XDKFirst
public import Revision.XDKHilbert

/-! Iterated differencing for arithmetic progression correlations; no ergodicity assumption. -/
@[expose] public section
noncomputable section
namespace Katznelson.Steps.Bands
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace ComplexConjugate
open Lifting.Averaging Lifting.Averaging.Walsh Lifting.Averaging.Weight

open Polynomial Lifting
variable (Z : Process) (B : Run)

theorem weight_bound (f : ℤ → ℝ) (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, f n ≤ 1)
    (α : ℝ) (p : Polynomial ℤ) : Bnd (fun n => f n * (beat α p n).re) := by
  refine ⟨1,fun n => ?_⟩
  rw [abs_mul,abs_of_nonneg (hf _)]
  have h : |(beat α p n).re| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq (unit_e _)
  exact (mul_le_mul (hg _) h (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem vanish {α : ℝ} (ha : Irrational α) (s : ℕ) {p : Polynomial ℤ}
    (hp : p.natDegree = s+1) (A : ℕ → Set Z.Y) (hA : ∀ i, MeasurableSet (A i)) :
    (law B).E (fun n => Z.μ.real (hits Z s A n) * (beat α p n).re) = 0 := by
  induction s generalizing p A with
  | zero => exact first Z B A ha hp
  | succ s ih =>
    let v := vec Z (hA 0) 1
    let w (i : ℕ) (n : ℤ) := vec Z (tail_meas s hA (n+i)) (beat α p (n+i))
    have hv : ‖v‖ ≤ 1 := vec_norm Z _ _ norm_one
    have hw (i n) : ‖w i n‖ ≤ 1 := vec_norm Z _ _ (unit_e _)
    apply bessel hv hw
    · intro i j hij
      have hd := difference_degree hp (a:=(j:ℤ)) (b:=(i:ℤ)) (by omega)
      have ht := pair_meas hA (i:ℤ) (j:ℤ)
      refine Eq.trans ?_ (ih hd _ ht)
      apply congrArg (law B).E
      funext n
      dsimp only [w]
      rw [vec_pair,beat_diff,cancel]
      have hm := hits_meas s ht n
      rw [measureReal_def,(Z.mp n).measure_preimage hm.nullMeasurableSet]
      rfl
    · intro i
      have ht := weight_bound (fun n => Z.μ.real (hits Z (s+1) A n))
        (fun _ => measureReal_nonneg) (fun _ => by simp) α p
      refine Eq.trans ?_ (invariance B ht i)
      apply congrArg (law B).E
      funext n
      dsimp only [v,w]
      rw [vec_pair,hits_succ,map_one,mul_one]

end Katznelson.Steps.Bands
end
