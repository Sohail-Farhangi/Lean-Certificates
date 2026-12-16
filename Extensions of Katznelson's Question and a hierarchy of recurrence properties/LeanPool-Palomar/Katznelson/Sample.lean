module
public import Katznelson.PolynomialGrid

@[expose] public section
noncomputable section
namespace Katznelson.Flag
open Function Multiplicative NilBohr NilBohr.NilSystems.Components NilBohr.Malcev

variable {I : Type} [Fintype I] [DecidableEq I]
    {f g : (I → ℝ) → Multiplicative ℝ} {k : ℕ}

def gridPoint (v : I → Fin (k+1)) : I → ℝ := fun i => (v i).val

theorem zero_sample (hf : Vanish k f) (hc : Continuous f)
    (h : ∀ v : I → Fin (k+1), f (gridPoint v) = 1) (x) : f x = 1 := by
  induction k generalizing f x with
  | zero => exact hf x
  | succ k ih =>
    have hp (i y) : f (y + basisPt i) = f y := by
      apply mul_inv_eq_one.mp
      refine ih (hf (basisPt i)) ((hc.comp (continuous_id.add continuous_const)).mul hc.inv) ?_ y
      intro v
      let a (j : I) : Fin (k+2) := (v j).castSucc
      let b (j : I) : Fin (k+2) := if i = j then (v j).succ else a j
      have hq : gridPoint v + basisPt i = gridPoint b := by
        funext j
        by_cases hi : i = j <;> simp [gridPoint,basisPt,b,a,hi]
      have ha : gridPoint v = gridPoint a := rfl
      rw [D,hq,ha,h,h,inv_one,mul_one]
    rw [periodic_poly hf hc hp]
    have hz : gridPoint (fun _ : I => (0:Fin (k+2))) = 0 := by ext; simp [gridPoint]
    rw [← hz,h]

omit [DecidableEq I] in
theorem unique_sample (hf : Vanish k f) (hg : Vanish k g) (hc : Continuous f)
    (hd : Continuous g) (h : ∀ v : I → Fin (k+1), f (gridPoint v) = g (gridPoint v)) :
    f = g := by
  classical
  exact funext fun x => div_eq_one.mp (zero_sample (vanish_div hf hg)
    (show Continuous (fun x => f x / g x) by
      simp only [div_eq_mul_inv]; exact hc.mul hd.inv) (fun v => div_eq_one.mpr (h v)) x)

end Katznelson.Flag
end
