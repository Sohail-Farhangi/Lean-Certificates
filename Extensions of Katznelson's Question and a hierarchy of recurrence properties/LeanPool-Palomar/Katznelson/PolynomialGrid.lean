module
public import Katznelson.GridChart

@[expose] public section
noncomputable section
namespace Katznelson.Flag
open Function Multiplicative NilBohr NilBohr.NilSystems.Components NilBohr.Malcev

open Finset
variable {I : Type} [Fintype I] [DecidableEq I]
  {f g : (I → ℝ) → Multiplicative ℝ} {k : ℕ}

def basisPt (i : I) : I → ℝ := fun j => if i = j then 1 else 0

theorem vanish_mono {A G : Type} [AddCommMonoid A] [Group G] {F : A → G}
    (h : Vanish k F) {m : ℕ} (hm : k ≤ m) : Vanish m F := by
  induction k generalizing m F with
  | zero =>
    induction m generalizing F with
    | zero => exact h
    | succ m ih =>
      intro u
      exact ih (F := D u F) (fun x => by rw [D,h _,h _,inv_one,mul_one]) (Nat.zero_le _)
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m => exact fun u => ih (h u) (by omega)

omit [Fintype I] [DecidableEq I] in
theorem vanish_div (hf : Vanish k f) (hg : Vanish k g) :
    Vanish k (fun x => f x / g x) := by
  induction k generalizing f g with
  | zero => exact fun x => by simp only [hf x,hg x,div_one]
  | succ k ih =>
    intro u
    have he : D u (fun x => f x / g x) = fun x => D u f x / D u g x := by
      funext x
      apply toAdd.injective
      simp only [D,div_eq_mul_inv,toAdd_mul,toAdd_inv]
      abel
    rw [he]
    exact ih (hf u) (hg u)

/-- A continuous polynomial with every unit coordinate period is constant.
Its differences have smaller degree and the same periods, so it is affine;
the periods kill its linear part. -/
theorem periodic_poly (hf : Vanish k f) (hc : Continuous f)
    (hp : ∀ i x, f (x + basisPt i) = f x) (x) : f x = f 0 := by
  induction k generalizing f x with
  | zero => exact (hf x).trans (hf 0).symm
  | succ k ih =>
    have h (y x) : D y f x = D y f 0 := by
      apply ih (hf y) ((hc.comp (continuous_id.add continuous_const)).mul hc.inv)
      intro i z
      rw [D,add_right_comm,hp,hp,D]
    let L : (I → ℝ) →+ ℝ :=
      { toFun := fun x => (f x).toAdd - (f 0).toAdd
        map_zero' := sub_self _
        map_add' := fun v w => by
          have ht := congrArg toAdd (h w v)
          simp only [D,toAdd_mul,toAdd_inv,zero_add] at ht
          linarith }
    have hl : Continuous L := (continuous_toAdd.comp hc).sub continuous_const
    have hz (i : I) : L (basisPt i) = 0 := by
      simpa [L] using sub_eq_zero.mpr (congrArg toAdd (hp i 0))
    have hv : ∑ i : I, x i • basisPt i = x := by
      funext j
      simp [Finset.sum_apply,basisPt]
    have he : L x = 0 := by
      rw [← hv,map_sum]
      exact sum_eq_zero fun i _ => by rw [map_real_smul L hl,hz,smul_zero]
    exact toAdd.injective (sub_eq_zero.mp he)

end Katznelson.Flag
end
