module

public import PMix.AxisShear
public import PMix.StableZero
public import PMix.PullOrbit

/-! # From one transvection permuting a finite family to all real parameters -/
@[expose] public section
noncomputable section
open Matrix Set PMix.Reversal
open scoped Matrix
namespace PMix.Wedge

variable {k : ℕ} {s : Set (Submodule ℝ (Blade k))}
  {J : Square k} {V : Submodule ℝ (Blade k)} {u : Row k} {t : ℝ}

def Holds (V : Submodule ℝ (Blade k)) (M : Square k) : Prop :=
  ∀ x y : Row k, cross x y ∈ V → cross (x ᵥ* M) (y ᵥ* M) ∈ V

theorem Holds.mul {S T : Square k} (h : Holds V S) (g : Holds V T) :
    Holds V (S*T) := by
  intro x y hx
  rw [← vecMul_vecMul,← vecMul_vecMul]
  exact g _ _ (h x y hx)

theorem cross_affine (J : Square k) (u x y : Row k) (a : ℝ) :
    cross (x ᵥ* bend J u a) (y ᵥ* bend J u a) =
      cross x y + a • (cross (x ᵥ* bend J u 1) (y ᵥ* bend J u 1) - cross x y) := by
  funext i j
  simp only [bend_vec,cross,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  ring

theorem Holds.all_parameters (h : Holds V (bend J u t)) (ht : t ≠ 0) (a : ℝ) :
    Holds V (bend J u a) := by
  intro x y hx
  have he := V.sub_mem (h x y hx) hx
  rw [cross_affine,add_sub_cancel_left] at he
  rw [cross_affine]
  exact V.add_mem hx (V.smul_mem _ ((V.smul_mem_iff ht).mp he))

theorem Permutes.bend_all (h : Permutes s (bend J u t)) (hs : s.Finite)
    (hJ : Jᵀ = -J) (ht : t ≠ 0) (hv : V ∈ s) (a : ℝ) : Holds V (bend J u a) := by
  obtain ⟨n,hn,he⟩ := h.period hs hv
  rw [bend_pow hJ] at he
  apply Holds.all_parameters (t := (n:ℝ)*t) _ (mul_ne_zero (by positivity) ht)
  intro x y hx
  rw [← push_cross]
  exact (show cross x y ∈ pull (bend J u (n*t)) V from he.symm ▸ hx)

theorem stable_of_axes
    (h : ∀ i : Fin k, ∃ a : ℝ, a ≠ 0 ∧ Permutes s (shear ℝ i a))
    (hs : s.Finite) (hv : V ∈ s) : Stable (form ℝ k) V := by
  have h1 (i : Fin k) (t : ℝ) : Holds V (shear ℝ i t) := by
    obtain ⟨b,hb,hi⟩ := h i
    rw [← bend_axis] at hi ⊢
    exact hi.bend_all hs (transpose_form _ _) hb hv t
  rintro u (⟨i,rfl⟩|⟨i,j,hi,rfl⟩)
  · rw [bend_axis]
    exact h1 i _
  · rw [shear_sum_axis hi]
    exact ((h1 _ _).mul (h1 _ _)).mul (h1 _ _)

end PMix.Wedge
