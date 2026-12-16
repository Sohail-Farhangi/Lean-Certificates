module
public import Katznelson.Rotation

/-! Two complex coordinates for each quaternion. -/
@[expose] public section
noncomputable section
namespace Katznelson.Spin

def pixel (q : Spin) (b : Bool) : ℂ := if b then w q else z q

theorem pixel_le (q : Spin) (b : Bool) : ‖pixel q b‖ ≤ 1 := by
  cases b <;> simp [pixel] <;> nlinarith [unit q,sq_nonneg ‖z q‖,sq_nonneg ‖w q‖]

theorem large_pixel (q : Spin) : ∃ b, 1/2 ≤ ‖pixel q b‖ := by
  by_cases h : 1/2 ≤ ‖z q‖
  · exact ⟨false,h⟩
  refine ⟨true,?_⟩
  change 1/2 ≤ ‖w q‖
  by_contra! hn
  nlinarith [unit q,norm_nonneg (z q),norm_nonneg (w q)]

theorem pixel_rotate (s : ℕ) (a : ℤ) (q : Spin) (b : Bool) :
    pixel (twist s a * q) b = ch a (root s) * pixel q b := by
  cases b <;> simp [pixel,twist,z_rot,w_rot,ch]

theorem pixel_dist (q p : Spin) (b : Bool) :
    ‖pixel q b - pixel p b‖ ≤ dist q p := by
  have he : joinQ (z q - z p) (w q - w p) = q.val - p.val := by
    ext <;> rfl
  have hs := joinQ_norm (z q - z p) (w q - w p)
  rw [he,← dist_eq_norm] at hs
  change _ ≤ dist q.val p.val
  cases b <;> simp only [pixel,Bool.false_eq_true,↓reduceIte] <;>
    nlinarith [sq_nonneg ‖z q-z p‖,sq_nonneg ‖w q-w p‖,dist_nonneg (x := q.val) (y := p.val)]

end Katznelson.Spin
end
