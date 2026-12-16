module
public import Katznelson.CutStop
public import Katznelson.CutClean

/-! Sufficiency of the explicit finite arithmetic and test estimates for prescription. -/
@[expose] public section
noncomputable section
namespace Katznelson.Limit
open Set Filter Topology TopologicalSpace MeasureTheory
open Palette Reading
open scoped Tower.Chain ENNReal

variable {V : ℕ → ℕ} {P : ℕ → Print V} {S : Set Profile}

structure Counts (P : ℕ → Print V) (S : Set Profile) where
  D : ℕ → ℕ
  large : ∀ i, 0 < D i
  rad : ∀ i, 0 < V i
  growth : ∑' i, (D i : ℝ≥0∞)⁻¹ ≠ ∞
  low : ∀ i, ∀ᶠ n in atTop, ∀ t, ((P n).pic.view t).w i = raw (D i) (V i) t
  inside : ∀ n t, ((P n).pic.cut t).fallback ∈ S ∧ ∀ j, ((P n).pic.cut t).p j ∈ S
  tiles : ∀ i, ConstantBlock (display P) (D i) i
  r : ℕ → ℝ≥0∞
  finite : ∑' i, r i ≠ ∞
  sparse : ∀ i, ∃ m : ℕ, 0 < m ∧ ∀ᶠ n in atTop, ∀ a : ℤ, block m
    (fun t => if ((P n).pic.view t).bad i then 1 else 0) a ≤ (r i).toReal*m

theorem selected (P : ℕ → Print V) (i n : ℕ) (t : ℤ) :
    answer i (move V t (display P n)) =
      choice ((P n).pic.cut t) ((P n).pic.view t) i := by
  simp only [answer,move,System.shift,display,Print.stream,zero_add]

theorem Counts.statistics (H : Counts P S)
    (hp : ∀ F, Continuous F → Nonempty (Moment (display P) F)) :
    Statistics (display P) S := by
  refine ⟨?_,?_,⟨H.r,H.finite,?_⟩,?_,hp⟩
  · intro i
    filter_upwards with n
    intro t
    rw [selected,choice]
    split
    · exact (H.inside n t).2 _
    exact (H.inside n t).1
  · intro i z
    apply uniform (H.large i) (H.rad i) _ z
    filter_upwards [H.low i] with n hn
    intro a
    rw [digit_print,hn]
  · intro i
    obtain ⟨m,hm,h⟩ := H.sparse i
    refine ⟨m,hm,?_⟩
    filter_upwards [h] with n hn
    intro a
    apply le_trans _ (hn a)
    apply Finset.sum_le_sum
    intro j _
    rw [← (move V).add]
    dsimp only
    by_cases hbad : ((P n).pic.view ((j:ℤ)+a)).bad i = true
    · rw [ite_eq_left hbad]
      unfold indicator
      split <;> norm_num
    rw [ite_eq_right hbad,indicator_of_notMem]
    simp only [mem_ofPred_eq,selected,not_ne_iff]
    exact choice_next (Bool.eq_false_iff.mpr hbad)
  intro s
  refine ⟨fun i => (s.natAbs : ℝ≥0∞) / H.D i,?_,fun i => shift_freq (H.large i) (H.tiles i) s⟩
  simp only [div_eq_mul_inv,ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top (by finiteness) H.growth

theorem finite_inputs {D : Archive} {L : ℕ → ℕ} {η : ℕ → ℝ≥0∞}
    (hS : IsClosed S) (hr : D.Repeats) (hη : ∑' i, η i ≠ ∞) (h : ∀ p ∈ S, Available D L η p)
    (d : Encodes P D) (W : Scans P D L) (H : Counts P S)
    (hp : ∀ F, Continuous F → Nonempty (Moment (display P) F)) : Prescribes D.forbidden S :=
  limit_prescription hS hr hη h (encoded d) W.schedule (H.statistics hp)

end Katznelson.Limit
end
