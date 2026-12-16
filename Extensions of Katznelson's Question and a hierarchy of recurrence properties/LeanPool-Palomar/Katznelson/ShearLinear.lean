module
public import NilBohr.MalcevLie

@[expose] public section
noncomputable section
namespace Katznelson.Steps.Skew
open Function Set Filter Topology

abbrev V (k : ℕ) := Fin k → ℝ
variable {k : ℕ}

def shear (x : V k) (i : Fin k) :=
  x i + if h : 0 < i.val then x ⟨i.val-1,by omega⟩ else 0

def mat (k : ℕ) : V k →ₗ[ℝ] V k where
  toFun := shear
  map_add' x y := by
    ext i; simp only [shear,Pi.add_apply];split_ifs <;> ring
  map_smul' r x := by
    ext i; simp only [RingHom.id_apply,shear,Pi.smul_apply,smul_eq_mul];split_ifs <;> ring

def back (x : V k) : (i : ℕ) → i < k → ℝ
  | 0,h => x ⟨0,h⟩
  | j+1,h => x ⟨j+1,h⟩ - back x j (by omega)

theorem mat_bijective (k : ℕ) : Bijective (mat k) := by
  have left (x : V k) (i : ℕ) (hi : i < k) : back (mat k x) i hi = x ⟨i,hi⟩ := by
    induction i with
    | zero => simp [back,mat,shear]
    | succ i ih =>
      rw [back,ih]
      simp [mat,shear]
  refine ⟨fun x y h => ?_,fun y => ⟨fun i => back y i.val i.isLt,?_⟩⟩
  · ext ⟨j,hj⟩
    exact (left x j hj).symm.trans (by rw [h,left])
  funext ⟨i,hi⟩
  cases i with
  | zero => simp [back,mat,shear]
  | succ j => simp [back,mat,shear]

def L (k : ℕ) : V k ≃ₗ[ℝ] V k := LinearEquiv.ofBijective (mat k) (mat_bijective k)
def A (n : ℤ) : V k ≃ₗ[ℝ] V k := (L k)^n

@[simp] theorem A_zero (x : V k) : A 0 x = x := by rw [A,zpow_zero]; rfl

theorem A_add (n m : ℤ) (x : V k) : A (n+m) x = A n (A m x) := by
  unfold A; rw [zpow_add];rfl

theorem A_one (x : V k) : A 1 x = shear x := by rw [A,zpow_one];rfl

theorem cont (n : ℤ) : Continuous (A (k := k) n) :=
  (A n).toLinearMap.continuous_of_finiteDimensional

theorem joint_continuous :
    Continuous (fun p : ℤ × V k => A p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  have hh : ∀ᶠ q : ℤ × V k in 𝓝 p, q.1 = p.1 :=
    (continuous_fst.tendsto p).eventually (show ∀ᶠ t in 𝓝 p.1, t = p.1 by simp [nhds_discrete])
  exact ((cont p.1).comp continuous_snd).continuousAt.congr
    (hh.mono fun q hq => by simp [hq])

end Katznelson.Steps.Skew
end
