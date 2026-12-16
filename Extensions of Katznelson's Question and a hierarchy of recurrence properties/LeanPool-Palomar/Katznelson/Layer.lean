module
public import Katznelson.Bump

/-! Two adjacent levels suffice, even when the number of levels is
chosen after the tolerance of the final assembly operation. -/
@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation

def index (x : ℝ) (b : Bool) : ℤ := 2 * slot (x/2) b + if b then 1 else 0
def layer (x : ℝ) (b : Bool) := (index x b).toNat

theorem index_error {x : ℝ} {b : Bool} (h : 0 < wt (x/2) b) :
    |x - (index x b:ℝ)| < 1 := by
  have he := abs_lt.mp (wt_active h)
  unfold index
  rw [abs_lt]
  cases b <;> simp [bias] at he ⊢ <;> constructor <;> linarith

theorem layer_error {x : ℝ} {n : ℕ} {b : Bool}
    (hx : 0 ≤ x) (hx' : x ≤ n) (h : 0 < wt (x/2) b) :
    layer x b ≤ n ∧ |x - (layer x b:ℝ)| < 1 := by
  have he := abs_lt.mp (index_error h)
  have h₁ : (-1:ℝ) < index x b := by linarith
  have h₂ : (index x b:ℝ) < (n:ℝ)+1 := by linarith
  have ha : (-1:ℤ) < index x b := by exact_mod_cast h₁
  have hb : index x b < (n:ℤ)+1 := by exact_mod_cast h₂
  unfold layer
  refine ⟨by omega,?_⟩
  have hcast : ((index x b).toNat:ℝ) = (index x b:ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ index x b)
  rw [hcast]
  exact index_error h

def speed (ρ : ℝ) := min (1/4) (ρ/4)

theorem speed_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < speed ρ := by
  unfold speed
  positivity

theorem layer_change {x y ρ : ℝ} (h : |y-x| ≤ speed ρ) (b : Bool) :
    |wt (y/2) b - wt (x/2) b| ≤ ρ := by
  have ht := wt_change (x/2) (y/2) b 0
  rw [Int.cast_zero,sub_zero,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at ht
  linarith [(le_min_iff.mp h).2]

theorem layer_same {x y ρ : ℝ} {b : Bool} (h : |y-x| ≤ speed ρ)
    (hx : 0 < wt (x/2) b) (hy : 0 < wt (y/2) b) : layer y b = layer x b := by
  have he : |y/2-x/2-((0:ℤ):ℝ)| ≤ 1/8 := by
    rw [Int.cast_zero,sub_zero,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [(le_min_iff.mp h).1]
  rw [layer,layer,index,index,slot_change hx hy he,add_zero]

end Katznelson.FiniteRotation
end
