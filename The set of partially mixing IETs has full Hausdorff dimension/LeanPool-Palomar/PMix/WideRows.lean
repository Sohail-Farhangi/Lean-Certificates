module

public import PMix.ColumnBlockSum

/-! # No height loss for block polynomials -/
@[expose] public section
noncomputable section
open PMix.Tower PMix.Sampling Finset
open scoped Classical
namespace PMix.Columns.Partitions

variable {A : Type*} (P : Partitions A) {p q s u v a : ℕ} {I J M : A}

def wide (p l : ℕ) (t : ℝ) (q : ℕ) (J I : A) : ℂ :=
    P.rows p t q J I * ((∑ a ∈ range l, phase (t*a)) / P.h p I)

theorem wide_entry (hp : p ≤ q) {l : ℕ} (hl : l ≤ P.h p I) (t : ℝ) (J : A) :
    ∑ v ∈ P.block p q l J I, phase (t*v) =
      (P.h q J : ℂ) * P.wide p l t q J I := by
  rw [P.block_sum hp hl,wide,← mul_assoc]
  have he := P.rows_eq p q t J I
  calc
    _ = (∑ a ∈ range l, phase (t*a)) * ∑ v ∈ P.occ p q J I, phase (t*v) := by
      rw [mul_sum]
      refine sum_congr rfl fun u _ ↦ ?_
      rw [sum_mul]
      exact sum_congr rfl fun a _ ↦ by rw [Nat.cast_add,mul_add,phase_add,mul_comm]
    _ = _ := by rw [he]; ring

theorem factors_wide [Fintype A] {x τ b : ℝ} {bad : ℕ → Prop} {K : ℕ}
    (fa : Factors (P.rows p x) bad p K x τ b) (l : ℕ) :
    Factors (P.wide p l x) bad p K x τ b := by
  refine ⟨fa.K_pos,fa.τ_pos,fa.weight,?_⟩
  intro i hi j hj J
  obtain ⟨W,hW,he⟩ := fa.decompose i hi j hj J
  refine ⟨W,?_,he⟩
  funext I
  rw [wide,hW,Stack.push,Stack.push,Finset.sum_apply,Finset.sum_apply,sum_mul]
  refine sum_congr rfl fun v _ ↦ ?_
  simp only [Stack.term,Pi.smul_apply,smul_eq_mul,wide,mul_assoc]

end PMix.Columns.Partitions
