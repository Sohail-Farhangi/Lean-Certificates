module

public import PMix.Frame

/-! # Primitive integral heights: a delayed test has nonzero wedge -/
@[expose] public section
noncomputable section
open Matrix PMix.Wedge PMix.Tree Finset
open scoped Matrix
namespace PMix.Window

variable {k : ℕ} {h z : Row k} {M : Square k}

/-- Equivalent formulation of primitivity on the real span. -/
def Primitive (h : Row k) := Grid h ∧ ∀ a : ℝ, Grid (a • h) → ∃ i : ℤ, a = i

theorem Primitive.after (hp : Primitive h) (hg : LatticeAction M) :
    Primitive (h ᵥ* M) := by
  refine ⟨(hg h).mpr hp.1,fun a ha ↦ hp.2 a ?_⟩
  rw [← hg,smul_vecMul]
  exact ha

theorem primitive_one [NeZero k] : Primitive (1 : Row k) := by
  refine ⟨⟨1,by ext; simp [integerRow]⟩,?_⟩
  rintro a ⟨i,hi⟩
  exact ⟨i 0,by simpa [integerRow] using congrFun hi 0⟩

theorem Primitive.nonparallel {δ η t : ℝ} (hp : Primitive h) (hh : Direction δ h)
    (hz : Grid z) (hc : close η t h z) (he : k * η < 1)
    (h₀ : 1 ≤ t * total h) (h₁ : 1 ≤ (1-t)*total h) :
    cross h z ≠ 0 := by
  intro hx
  have hv := hh.center_bound z
  rw [altitude,hx,norm_zero,zero_div,mul_zero] at hv
  have hy := sub_eq_zero.mp (norm_le_zero_iff.mp hv)
  obtain ⟨i,hi⟩ := hp.2 (total z / total h) (by rw [←hy];exact hz)
  have hs := (hc.project hh.pos).trans_lt he
  rw [hi] at hs
  rcases (show i ≤ 0 ∨ 1 ≤ i by omega) with hu|hu
  · have hu' : (i:ℝ) ≤ 0 := by exact_mod_cast hu
    linarith only [h₀,hs,mul_le_mul_of_nonneg_right
      (show t ≤ |(i:ℝ)-t| by linarith [neg_le_abs ((i:ℝ)-t)]) hh.pos.le]
  · have hu' : (1:ℝ) ≤ i := by exact_mod_cast hu
    linarith only [h₁,hs,mul_le_mul_of_nonneg_right
      (show 1-t ≤ |(i:ℝ)-t| by linarith [le_abs_self ((i:ℝ)-t)]) hh.pos.le]

variable {ι : Type*} {δ : ℝ} {A : ι → Square k}

theorem height_growth (ha : Rich A δ) (hh : Direction δ h) (w : List ι) :
    2^w.length * total h ≤ total (h ᵥ* multiply A w) := by
  induction w generalizing h with
  | nil => simp [multiply]
  | cons i w ih =>
    have he : 2 * total h ≤ total (h ᵥ* A i) := by
      rw [total_vec,total,mul_sum]
      exact sum_le_sum fun j _ ↦ by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (ha.grows i j) (hh.nonneg j)
    change 2^(w.length+1) * total h ≤ total (h ᵥ* (A i * multiply A w))
    rw [pow_succ,mul_assoc,← vecMul_vecMul]
    exact (mul_le_mul_of_nonneg_left he (by positivity)).trans (ih (hh.image (ha.adm i)))

end PMix.Window
