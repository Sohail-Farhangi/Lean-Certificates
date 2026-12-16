module
public import Katznelson.BandCurve

/-! Shared-band error is paid only once, not once per rank. -/
@[expose] public section
noncomputable section
namespace Katznelson.Channels
open Finset
open scoped ENNReal ComplexConjugate

variable {B : ℕ} {β : ℝ} {f : Fin B → ℂ}

def mean {I : Type} [Fintype I] (s : I → ℂ) := (∑ i, s i) / Fintype.card I

theorem curve_band (h : Curve β f) (hp : 0 < B) (hb : 0 ≤ β) :
    ∃ j : Fin B, ∃ g : Fin B → ℝ, (∀ i, 0 ≤ g i ∧ g i ≤ 1) ∧
      ∀ i, ‖f i - g i‖ ≤ β + if i = j then 1 else 0 := by
  classical
  obtain ⟨j,hj⟩ : ∃ j : Fin B, ∀ i, Rough β (f i) → i = j := by
    by_cases hh : ∃ j, Rough β (f j)
    · obtain ⟨j,hj⟩ := hh
      exact ⟨j,fun _ hi => unique_rough h hi hj⟩
    exact ⟨⟨0,hp⟩,fun i hi => (hh ⟨i,hi⟩).elim⟩
  refine ⟨j,fun i => if f i = 1 then 1 else 0,fun i => ?_,fun i => ?_⟩
  · dsimp only
    split <;> norm_num
  dsimp only
  by_cases he : f i = 1
  · simp [he]
    split <;> linarith
  rw [ite_eq_right he,Complex.ofReal_zero,sub_zero]
  split
  · exact (h.bounded i).trans (le_add_of_nonneg_left hb)
  · next hn =>
    rw [add_zero]
    exact le_of_not_gt (fun ht => hn (hj i ⟨he,ht⟩))

theorem curve_close (h : Curve β f) (hp : 0 < B) (hb : 0 ≤ β) :
    ∃ r : ℝ, r ∈ Set.Icc 0 1 ∧ ‖mean f - r‖ ≤ 1/(B:ℝ) + β := by
  obtain ⟨j,g,hu,hd⟩ := curve_band h hp hb
  have hB : (0:ℝ) < B := by positivity
  refine ⟨(∑ i, g i) / B,⟨div_nonneg (sum_nonneg fun i _ => (hu i).1) hB.le,?_⟩,?_⟩
  · rw [div_le_iff₀ hB,one_mul]
    simpa using sum_le_sum (s:=univ) (fun i _ => (hu i).2)
  rw [mean,Fintype.card_fin,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_sum,
    ← sub_div,← sum_sub_distrib,norm_div,Complex.norm_natCast,div_le_iff₀ hB]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun i _ => hd i)).trans
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_ite_eq',
    ite_eq_left (mem_univ j),add_mul,div_mul_cancel₀ _ hB.ne']
  exact le_of_eq (by ring)

end Katznelson.Channels
end
