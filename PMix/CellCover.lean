module

public import PMix.CellCost
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # Choice of grid size and covering properties -/
@[expose] public section
noncomputable section
namespace PMix.Sampling

variable {G i : ℕ} {S β t : ℝ}

theorem size_exists (hs : 1 ≤ S) (hb : 0 < β) :
    ∃ G : ℕ, 0 < G ∧ 16*S ≤ G ∧ (G:ℝ) ≤ (17+β⁻¹)*S ∧ (1/G)*S < β := by
  let X := (16+β⁻¹)*S
  let G := ⌊X⌋₊ + 1
  have h₁ : X < G := by simpa only [G,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one X
  have h₂ : (G:ℝ) ≤ X + 1 := by
    rw [show G = ⌊X⌋₊ + 1 from rfl,Nat.cast_add,Nat.cast_one]
    exact add_le_add (Nat.floor_le (by unfold X; positivity)) le_rfl
  have hp : 0 < G := Nat.succ_pos _
  have hp' : 0 < (G:ℝ) := Nat.cast_pos.mpr hp
  unfold X at h₁ h₂
  refine ⟨G,hp,by linarith [mul_nonneg (inv_nonneg.mpr hb.le) (zero_le_one.trans hs)],
    by linarith,?_⟩
  rw [div_mul_eq_mul_div,one_mul,div_lt_iff₀ hp']
  exact (inv_mul_lt_iff₀ hb).mp (by linarith)

theorem covered (hg : 0 < G) (ht : t ∈ Set.Ico 0 1) : ∃ i : Fin G, t ∈ cell G i := by
  have hg' : 0 < (G:ℝ) := Nat.cast_pos.mpr hg
  have hn := mul_nonneg ht.1 hg'.le
  have hi := Nat.floor_le hn
  have hu := Nat.lt_floor_add_one (t*G)
  have h : ⌊t * G⌋₊ < G := Nat.cast_lt (α:=ℝ) |>.mp
    (hi.trans_lt (by simpa using mul_lt_mul_of_pos_right ht.2 hg'))
  refine ⟨⟨_,h⟩,(div_le_iff₀ hg').mpr hi,?_⟩
  unfold node
  rw [← add_div]
  exact (le_div_iff₀ hg').mpr hu.le

theorem cell_diam {x y : ℝ} (hx : x ∈ cell G i) (hy : y ∈ cell G i) :
    |x-y| ≤ 1/G := by
  rw [abs_le]
  constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]

end PMix.Sampling
