module
public import Katznelson.Pixels
public import Katznelson.Reducer

/-! A finite patching lemma. A formula need only be controlled on
pairs of points where both of its weights are positive. -/
@[expose] public section
noncomputable section
namespace Katznelson
open Spin
variable {ι : Type}

def Peaked (w : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧ ∃ i, w i = 1

def blendVec (w : ι → ℝ) (F : ι → Spin) (i : ι × Bool) : ℂ :=
  (w i.1:ℂ) * pixel (F i.1) i.2

theorem Peaked.lower [Fintype ι] {w : ι → ℝ} (h : Peaked w) (F : ι → Spin) :
    1/2 ≤ ‖blendVec w F‖ := by
  obtain ⟨j,hj⟩ := h.2
  obtain ⟨b,hb⟩ := large_pixel (F j)
  apply le_trans _ (norm_le_pi_norm _ (j,b))
  simpa [blendVec,hj] using hb

theorem weight_change (r t : ℝ) (q : Spin) (b : Bool) :
    ‖(t:ℂ) * pixel q b - (r:ℂ) * pixel q b‖ ≤ |t-r| := by
  rw [← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (pixel_le _ _)

theorem weighted_pixel {r t ρ : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (hr' : r ≤ 1)
    (hρ : 0 < ρ) (he : |t-r| ≤ ρ) {p q : Spin} (b : Bool)
    (h : 0 < r → 0 < t → dist q p ≤ ρ) :
    ‖(t:ℂ) * pixel q b - (r:ℂ) * pixel p b‖ ≤ 2*ρ := by
  rcases eq_or_lt_of_le hr with h₀|h₀
  · subst r
    simpa using (weight_change 0 t q b).trans (he.trans (by linarith : ρ ≤ 2 * ρ))
  rcases eq_or_lt_of_le ht with h₁|h₁
  · subst t
    simpa using (weight_change r 0 p b).trans (he.trans (by linarith : ρ ≤ 2 * ρ))
  apply (norm_sub_le_norm_sub_add_norm_sub _ ((r:ℂ) * pixel q b) _).trans
  rw [two_mul,← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr]
  exact add_le_add ((weight_change r t q b).trans he)
    ((mul_le_of_le_one_left (norm_nonneg _) hr').trans ((pixel_dist _ _ _).trans (h h₀ h₁)))

structure Blender (ι : Type) (m : ℕ) (ε : ℝ) where
  s : ℕ
  order : 2 ≤ s
  tol : ℝ
  pos : 0 < tol
  g : (ι → ℝ) → (ι → Spin) → Spin
  ok : ∀ (a : ℤ) (w v : ι → ℝ) (F G : ι → Spin), Peaked w → Peaked v →
    (∀ i, |v i - w i| ≤ tol) →
    (∀ i, 0 < w i → 0 < v i → dist (G i) (twist s a * F i) ≤ tol) →
    dist (g v G) (twist m a * g w F) ≤ ε

theorem blender_multiple (ι : Type) [Fintype ι] [Nonempty ι] {m : ℕ} (hm : 2 ≤ m)
    {ε : ℝ} (hε : 0 < ε) : ∃ b : Blender ι m ε, m ∣ b.s := by
  obtain ⟨R,hdiv⟩ := reducer_multiple (ι × Bool) hm hε
  have ht := R.pos
  refine ⟨⟨R.s,R.order,R.tol/4,by positivity,fun w F => R.g (blendVec w F),?_⟩,hdiv⟩
  intro a w v F G hw hv hweight h
  have hl := hw.lower F
  have hl' := hv.lower G
  refine (R.ok a _ _ (norm_pos_iff.mp (by linarith)) (norm_pos_iff.mp (by linarith)) ?_).le
  rintro ⟨i,b⟩
  have he := weighted_pixel (hw.1 i).1 (hv.1 i).1 (hw.1 i).2 (by positivity)
    (hweight i) b (h i)
  rw [pixel_rotate,mul_left_comm (w i:ℂ)] at he
  exact he.trans (by nlinarith)

theorem blender (ι : Type) [Fintype ι] [Nonempty ι] {m : ℕ} (hm : 2 ≤ m)
    {ε : ℝ} (hε : 0 < ε) : Nonempty (Blender ι m ε) := by
  obtain ⟨b,_⟩ := blender_multiple ι hm hε
  exact ⟨b⟩

end Katznelson
end
