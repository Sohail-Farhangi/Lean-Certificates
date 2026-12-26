module

public import IET.ClockRational
public import IET.HierarchyCovariance

/-!
# Numerical prefix products on the adapted torus
-/

@[expose] public section
noncomputable section

namespace IET.Clock

open MeasureTheory IET.Boundary IET.Hierarchy IET.Prefix IET.QuotientLine
open scoped Matrix ComplexConjugate

variable {Δ Γ ι G : Type*} [AddCommGroup Δ] [AddCommGroup Γ] [AddCommGroup G]
  [DecidableEq ι]

theorem row_neg (π : Δ →+ Γ) (θ : Phase Δ) (χ : Phase Γ) (g : ι → Δ) (w : List ι)
    (a : Δ) (i : ι) :
    row (-g) (fun v => phase π θ χ (.ofAdd v)) w (-a) i =
    conj (row g (fun v => phase π θ χ (.ofAdd v)) w a i) := by
  induction w generalizing a with
  | nil => simp [row,starts]
  | cons b w ih =>
    rw [row_cons,row_cons,map_add,Pi.neg_apply,← neg_add,ih,phase_neg]
    by_cases h : b = i <;> simp [h]

theorem product_neg (π : Δ →+ Γ) (θ : Phase Δ) (χ : Phase Γ) (g : ι → Δ)
    (w : ι → List ι) :
    (product π θ χ (-g) w)ᵀ = (product π θ χ g w)ᴴ := by
  ext i j
  simpa only [neg_zero] using! row_neg π θ χ g (w j) 0 i

namespace Frame

variable {h : ℕ → G →+ ℤ} {r : G →+ ℝ}
  [MeasurableSpace Circle] {s : Scales h r} {ν : Measure (Phase (Full h))} (F : Frame s ν)

omit [DecidableEq ι] in
theorem evaluation_eq (z : Fin F.k → Circle) :
    evaluation z = evaluate F.π (F.θ (F.T z).1) (F.T z).2 := by
  have he : evalMonomial z = phase F.π (F.θ (F.T z).1) (F.T z).2 :=
    MonoidHom.ext fun x => F.eval_split z x.toAdd
  rw [evaluation,evaluate,he]

def numerical (g : ι → (Fin F.k → ℤ)) (w : ι → List ι) (z : Fin F.k → Circle) :=
  product F.π (F.θ (F.T z).1) (F.T z).2 g w

theorem evaluation_product (g : ι → (Fin F.k → ℤ)) (w : ι → List ι) (z : Fin F.k → Circle) :
    (polynomial g w).map (evaluation z) = F.numerical g w z := by
  ext i j
  rw [F.evaluation_eq]
  exact evaluate_polynomial _ _ _ _ _ i j

theorem evaluation_opposite (g : ι → (Fin F.k → ℤ)) (w : ι → List ι) (z : Fin F.k → Circle) :
    ((polynomial (-g) w).map (evaluation z))ᵀ = (F.numerical g w z)ᴴ := by
  rw [F.evaluation_product]
  exact product_neg _ _ _ _ _

end Frame

end IET.Clock

end
