module
public import PMix.Gain
public import Mathlib.Tactic.Positivity

/-! # Height budget for the distinguished labels -/
@[expose] public section
noncomputable section
open Finset
namespace PMix.Rauzy

variable {α : Type*} {R : Finset α} {x : α → ℝ} {M K : ℝ}

def Large (R : Finset α) (x : α → ℝ) (M : ℝ) := ∀ i ∈ R, M ≤ x i

def pay (R : Finset α) (x : α → ℝ) (M : ℝ) := ∏ i ∈ R, x i / M

theorem pay_le (hM : 0 < M) (hx : Tall x) (h : ∀ i, x i ≤ K*M) :
    pay R x M ≤ K ^ R.card := by
  rw [pay, ← prod_const]
  exact prod_le_prod₀ (fun _ _ ↦ (div_pos (hx.pos _) hM).le)
    (fun i _ ↦ (div_le_iff₀ hM).mpr (h i))

theorem Large.pay_ge (h : Large R x M) (hM : 0 < M) : 1 ≤ pay R x M :=
  one_le_prod₀ fun i hi ↦ (one_le_div hM).mpr (h i hi)

theorem Large.le_of_pay_le (h : Large R x M) (hM : 0 < M)
    (hK : pay R x M ≤ K) {i : α} (hi : i ∈ R) : x i ≤ K*M := by
  classical
  apply (div_le_iff₀ hM).mp
  have he : 1 ≤ pay (R.erase i) x M :=
    Large.pay_ge (fun j hj ↦ h j (mem_erase.mp hj).2) hM
  have hpos := hM.trans_le (h i hi)
  refine ((le_mul_of_one_le_right (div_pos hpos hM).le he).trans_eq ?_).trans hK
  exact mul_prod_erase R (fun j ↦ x j / M) hi

variable [DecidableEq α]

theorem Large.gain (h : Large R x M) (hx : Tall x) (a b : α) :
    Large R (PMix.Rauzy.gain a b x) M :=
  fun i hi ↦ (h i hi).trans (hx.le_gain a b i)

theorem Large.insert (h : Large R x M) {i : α} (hi : M ≤ x i) :
    Large (Insert.insert i R) x M := by
  intro j hj
  rcases mem_insert.mp hj with rfl|he
  · exact hi
  · exact h j he

theorem Large.extend (h : Large R x M) (hx : Tall x)
    {a : α} (ha : a ∈ R) (b : α) :
    Large (Insert.insert b R) (PMix.Rauzy.gain a b x) M := by
  apply (h.gain hx a b).insert
  rw [gain_self]
  exact (h a ha).trans (le_add_of_nonneg_left (hx.pos b).le)

omit [DecidableEq α] in
theorem Tall.odds_lower (hx : Tall x) (hK : 0 < K)
    (hu : ∀ i, x i ≤ K*M) (a : α) {b : α} (hb : M ≤ x b) :
    (2*K)⁻¹ ≤ odds a b x := by
  rw [odds,inv_le_iff_one_le_mul₀ (by positivity : 0 < 2*K),mul_comm _ (2*K),← mul_div_assoc,
    one_le_div (add_pos (hx.pos b) (hx.pos a))]
  linarith only [hu a,hu b,mul_le_mul_of_nonneg_left hb hK.le]

end PMix.Rauzy
