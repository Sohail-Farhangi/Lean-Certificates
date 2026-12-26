module
public import IET.ChartBalanced

/-! # Area conservation and height bounds under balanced induction -/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
namespace IET.Chart
noncomputable section
open scoped Classical
variable {T : ℝ → ℝ} {ι κ : Type} [Fintype ι] [Fintype κ]
    {L : Layout ι} {P : Layout κ} {C : Base} {r : ι → ℝ}

theorem cost_count (r : ι → ℝ) (w : List ι) :
    cost r w = ∑ i, ((w.count i : ℝ) * r i) := by
  induction w with
  | nil => simp
  | cons i w ih =>
    have he (j : ι) : (((i::w).count j : ℝ) * r j) =
        (w.count j : ℝ) * r j + (if j = i then r j else 0) := by
      by_cases hi : i = j
      · subst j; simp [add_mul]
      simp [hi, Ne.symm hi]
    simp_rw [he]
    rw [cost_cons,ih,Finset.sum_add_distrib]
    simp [add_comm]

theorem Induction.Balanced.volume {I : Induction L P C} (h : I.Balanced) (r : ι → ℝ) :
    ∑ j, P.w j * I.roof r j = ∑ i, L.w i * r i := by
  simp only [Induction.roof,cost_count,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← h i,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem Induction.minimal (I : Induction L P C) (h : Minimal T L r)
    (hc : Fintype.card ι = Fintype.card κ) : Minimal T P (I.roof r) :=
  ⟨I.roof_pos h.pos,I.realized h.realized,fun d he => hc.ge.trans (h.least d he)⟩

theorem Walk.cost_lower {s : Set ℝ} {u : ℝ} {w : List ι} (h : Walk L C s u w)
    {c : ℝ} (hc : 0 < c) (hr : ∀ i, c ≤ r i) : c ≤ cost r w := by
  induction h with
  | @single _ i _ => simpa using hr i
  | @cons _ i _ _ _ _ ih =>
    rw [cost_cons]
    exact (hr i).trans (le_add_of_nonneg_right (hc.le.trans ih))

theorem Induction.lower (I : Induction L P C) {c : ℝ} (hc : 0 < c) (hr : ∀ i, c ≤ r i)
    (j : κ) : C.a * c ≤ I.roof r j :=
  mul_le_mul_of_nonneg_left ((I.walk j).cost_lower hc hr) C.pos.le

end
end IET.Chart
