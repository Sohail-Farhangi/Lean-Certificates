module
public import Revision.Charged
public import Revision.Scalars
public import Revision.ToSpin

/-! Coupling two columns; at the least active diagonal no cancellation is possible. -/
@[expose] public section
noncomputable section
namespace Katznelson.CentralShift
open Finset


abbrev Twin (p : ℕ) := SU p × SU (p+1)
variable {p : ℕ} [NeZero p]
def pivot (p : ℕ) [NeZero p] : Twin p := (centre p,centre (p+1))

def terms (p : ℕ) [NeZero p] (k : ℤ) (j : Fin (2*p)) (g : Twin p) : ℂ :=
  ∑ a : Fin p, ∑ b : Fin (p+1), if a.val+b.val = j.val then
    charged (k+j.val) (g.1.val a 0) * charged (-(k+j.val)) (g.2.val b 0) else 0

theorem terms_cont (k : ℤ) (j : Fin (2*p)) : Continuous (terms p k j) := by
  refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
  by_cases e : a.val+b.val = j.val
  · simp only [ite_eq_left e]
    exact ((charged_cont _).comp ((entry a 0).comp continuous_fst)).mul
      ((charged_cont _).comp ((entry b 0).comp continuous_snd))
  simp only [ite_eq_right e]
  exact continuous_const

theorem terms_wave (k : ℤ) : Wave (p*(p+1)) (pivot p) k (terms p k) := by
  intro j g
  rw [← combine (NeZero.pos p)]
  unfold terms
  simp only [pivot,Prod.fst_mul,Prod.snd_mul,act,charged_step,mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  split <;> ring

omit [NeZero p] in
theorem least_nz (A : SU p) (j : Fin p) :
    ∃ i, A.val i j ≠ 0 ∧ ∀ l, A.val l j ≠ 0 → i ≤ l := by
  classical
  let s := univ.filter fun i => A.val i j ≠ 0
  obtain ⟨k,hk⟩ := column A j
  have h : s.Nonempty := ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩⟩
  exact ⟨_,(mem_filter.mp (min'_mem s h)).2,
    fun l hl => min'_le s l (mem_filter.mpr ⟨mem_univ l,hl⟩)⟩

theorem terms_nz (k : ℤ) : Nonvanishing (terms p k) := by
  intro g
  obtain ⟨u,hu,ha⟩ := least_nz g.1 0
  obtain ⟨v,hv,hb⟩ := least_nz g.2 0
  let j : Fin (2*p) := ⟨u.val+v.val,by omega⟩
  refine ⟨j,?_⟩
  unfold terms
  rw [sum_eq_single_of_mem u (mem_univ _)]
  · rw [sum_eq_single_of_mem v (mem_univ _),ite_eq_left (by rfl)]
    · exact mul_ne_zero (charged_nonzero _ hu) (charged_nonzero _ hv)
    intro b _ h
    exact ite_eq_right (by dsimp [j]; omega)
  intro a _ h
  apply sum_eq_zero
  intro b _
  split
  · by_cases he : g.1.val a 0 = 0
    · rw [he,charged_zero,zero_mul]
    have e : g.2.val b 0 = 0 := by
      by_contra ne
      have := ha a he
      have := hb b ne
      dsimp [j] at *
      omega
    rw [e,charged_zero,mul_zero]
  rfl

end Katznelson.CentralShift
end
