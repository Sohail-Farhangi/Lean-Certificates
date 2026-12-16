module
public import Katznelson.ProbePatch

/-! A translation-invariant chord bound controls the change in each projected row. -/
@[expose] public section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

variable {m r M d s : ℕ} {q : Axis r m → ℕ} [∀ i, NeZero (q i)]

def Near {q : Axis r m → ℕ} (x y : Grid q) (ε : ℝ) :=
  ∀ i, ‖signal (x i) - signal (y i)‖ ≤ ε

variable {x x' y y' : Grid q} {ε η : ℝ}

omit [∀ i, NeZero (q i)] in
theorem near_self (x : Grid q) : Near x x 0 := fun _ => by simp

theorem Near.add (h : Near x y ε) (g : Near x' y' η) : Near (x+x') (y+y') (ε+η) := by
  intro i
  rw [Pi.add_apply,Pi.add_apply,sig_add,sig_add]
  exact (product_dist (signal_unit _) (signal_unit _)).trans (add_le_add (h i) (g i))

theorem Near.neg (h : Near x y ε) : Near (-x) (-y) ε := by
  intro i
  rw [Pi.neg_apply,Pi.neg_apply,sig_rev]
  exact h i

theorem Near.translate (h : Near x y ε) (a : Grid q) : Near (x+a) (y+a) ε := by
  simpa only [add_zero] using h.add (near_self a)

omit [∀ i, NeZero (q i)] in
theorem Near.bound (h : Near x y ε) (i : Fin r) :
    ‖array x i - array y i‖ ≤ (4*m:ℕ)*ε := by
  rw [array,array,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s:=univ) (fun j _ => h (i,j))

theorem Near.mask {R T : ℕ} (h : Near x y ε) (a : Grid q) (hl : Low R (x+a))
    (he : (4*m:ℕ)*ε + R ≤ (T:ℝ)) : Low T (y+a) := by
  intro i
  have hb := norm_sub_le (array (x+a) i) (array (x+a) i - array (y+a) i)
  rw [sub_sub_cancel] at hb
  exact hb.trans ((add_le_add (hl i) ((h.translate a).bound i)).trans (by rwa [add_comm]))

end Katznelson.Probes
end
