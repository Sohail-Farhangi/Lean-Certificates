module

public import PMix.WordMoment
public import PMix.FreeDrift

/-! # A strict negative moment for the flag cocycle, uniform over flags -/
@[expose] public section
noncomputable section
open Matrix Finset PMix.Tree Filter
open scoped Matrix
namespace PMix.Wedge

variable {k : ℕ} {δ : ℝ} {ι : Type*} [Fintype ι] {A : ι → Square k}

theorem increment_bound (ha : ∀ i, Admissible δ (A i)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (w : List ι) (x : Flag k δ),
      |increment (multiply A w) x| ≤ w.length * B := by
  have hi (i : ι) : ∃ a : ℝ, ∀ x : Flag k δ, |increment (A i) x| ≤ a := by
    obtain ⟨a,h⟩ := (isCompact_range (increment_cont (ha i)).abs).bddAbove
    exact ⟨a,fun x ↦ h ⟨x,rfl⟩⟩
  choose a h using hi
  let B := ∑ i, |a i|
  refine ⟨B,sum_nonneg (fun _ _ ↦ abs_nonneg _),?_⟩
  intro w
  induction w with
  | nil =>
    intro x
    change |Real.log (flux 1 x.1.1 x.1.2)| ≤ _
    rw [flux,vecMul_one,vecMul_one,x.2.1.unit,x.2.1.total_one,div_one,Real.log_one]
    simp
  | cons i w ih =>
    intro x
    have hi : |increment (A i) x| ≤ B :=
      (h i x).trans ((le_abs_self _).trans (single_le_sum (fun j _ ↦ abs_nonneg (a j)) (mem_univ i)))
    change |increment (A i * multiply A w) x| ≤ _
    rw [increment_mul (ha i) (Admissible.words ha w),List.length_cons,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm (_ * B)]
    exact (abs_add_le _ _).trans (add_le_add hi (ih _))

open PMix.NegativeMoment

theorem Rich.negative (h : Rich A δ) (P : Dictionary ι) :
    ∃ (m : ℕ) (θ q : ℝ), 0 < m ∧ 0 < θ ∧ 0 < q ∧ ∀ j (x : Flag k δ),
      P.iid.ev j m (fun w ↦ Real.exp (-θ * increment (multiply A w) x)) ≤ Real.exp (-q) := by
  obtain ⟨a,ha,hs⟩ := h.uniform P
  obtain ⟨m,hm,hn⟩ := (hs.and (eventually_gt_atTop 0)).exists
  obtain ⟨B,_,hb⟩ := increment_bound h.adm
  have hp := mul_pos (Nat.cast_pos.mpr hn) ha
  let θ := cutoff (m*a) (m*B)
  have ht : 0 < θ := cutoff_pos hp _
  have hf := factor_bounds hp ht (le_refl θ : θ ≤ cutoff (m*a) (m*B))
  have hf' := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hf.1
  refine ⟨m,θ,-Real.log (NegativeMoment.factor (m*a) θ),hn,ht,
    neg_pos.mpr (Real.log_neg hf' hf.2),fun j x ↦ ?_⟩
  rw [neg_neg,Real.exp_log hf']
  exact P.iid.exp_bound _ (fun w hw ↦ (hb w x).trans_eq (by rw [hw])) (hm j x)
    ht.le (le_refl θ : θ ≤ cutoff (m*a) (m*B))

end PMix.Wedge
