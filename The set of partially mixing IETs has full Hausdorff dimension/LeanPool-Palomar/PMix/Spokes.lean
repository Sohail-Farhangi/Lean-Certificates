module

public import PMix.BladeTest
public import PMix.Pairing

/-! # Elementary transvections separate decomposable tests

It suffices to use coordinate directions and sums of two coordinates.
No assertion about all the weight spaces of the exterior square is needed.
-/
@[expose] public section
noncomputable section
open Matrix
open scoped Matrix
namespace PMix.Wedge
variable {k : ℕ} {u x y a b : Row k} {J M : Square k}

def axis (i : Fin k) : Row k := Pi.single i 1
def Spoke (u : Row k) := (∃ i, u = axis i) ∨ (∃ i j, i ≠ j ∧ u = axis i + axis j)

def bend (J : Square k) (u : Row k) (t : ℝ) :=
  1 + t • vecMulVec u (u ᵥ* J)

theorem dot_axis (x : Row k) (i : Fin k) : x ⬝ᵥ axis i = x i := by
  rw [axis,dotProduct_single,mul_one]

theorem axis_dot (x : Row k) (i : Fin k) : axis i ⬝ᵥ x = x i := by
  rw [dotProduct_comm,dot_axis]

theorem bend_vec (J : Square k) (u : Row k) (t : ℝ) (x : Row k) :
    x ᵥ* bend J u t = x + (t * (x ⬝ᵥ u)) • (u ᵥ* J) := by
  rw [bend,vecMul_add,vecMul_one,vecMul_smul,vecMul_vecMulVec,smul_smul]

theorem bend_dot (J : Square k) (u : Row k) (t : ℝ) (x a : Row k) :
    (x ᵥ* bend J u t) ⬝ᵥ a = x ⬝ᵥ a + t * (x ⬝ᵥ u) * (u ⬝ᵥ (J *ᵥ a)) := by
  rw [bend_vec,add_dotProduct,smul_dotProduct,smul_eq_mul,Matrix.dotProduct_mulVec]

theorem spoke_nonzero (hx : x ≠ 0) (ha : a ≠ 0) :
    ∃ u, Spoke u ∧ x ⬝ᵥ u ≠ 0 ∧ u ⬝ᵥ a ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ha
  change x i ≠ 0 at hi
  change a j ≠ 0 at hj
  by_cases h : a i = 0
  · by_cases g : x j = 0
    · refine ⟨axis i + axis j,Or.inr ⟨i,j,fun he ↦ hi (he.symm ▸ g),rfl⟩,?_,?_⟩
      · rw [dotProduct_add,dot_axis,dot_axis,g,add_zero]
        exact hi
      · rw [add_dotProduct,axis_dot,axis_dot,h,zero_add]
        exact hj
    · exact ⟨_,Or.inl ⟨j,rfl⟩,by rwa [dot_axis],by rwa [axis_dot]⟩
  · exact ⟨_,Or.inl ⟨i,rfl⟩,by rwa [dot_axis],by rwa [axis_dot]⟩

end PMix.Wedge
