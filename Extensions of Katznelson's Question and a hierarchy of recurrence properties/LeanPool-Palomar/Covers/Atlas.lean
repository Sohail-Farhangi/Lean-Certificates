module
public import Covers.Read

/-! The strict product cover, including both poles and every boundary. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Charts
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Eleven

structure Atlas where
  f : Index → Vec → ℝ
  h : Index → Vec → ℝ
  cf : ∀ i, Continuous (f i)
  ch : ∀ i, Continuous (h i)
  oddF : ∀ i x, f i (-x) = -f i x
  oddH : ∀ i x, h i (-x) = -h i x
  thinF : ∀ i, ThinLevels (f i)
  thinH : ∀ i, ThinLevels (h i)
  cover : ∀ x y, UnitVec x → UnitVec y → ∃ i, 0 < f i x ∧ 0 < h i y

theorem lemma27_1 : Nonempty Atlas := by
  obtain ⟨g,hg,ho,hs,ht⟩ := fan
  refine ⟨⟨read g,fun i => atV (row i),rd_cont hg,right_cont,rd_odd ho,right_odd,
    read_thin ht,row_thin,fun x y hx hy => ?_⟩⟩
  have aux : ∃ i j, side i = true ∧ side j ≠ true ∧ 0 < atV (row i) y ∧
      0 < atV (row j) y ∧ (g (x 0) (x 1) j < g (x 0) (x 1) i ∨
      (g (x 0) (x 1) j = 0 ∧ g (x 0) (x 1) i = 0 ∧ x 2 ≠ 0)) := by
    by_cases h : 0 < |x 0| + |x 1|
    · obtain ⟨i,j,u,v,a,b,c⟩ := hs _ _ h true y hy
      exact ⟨i,j,u,v,a,b,Or.inl c⟩
    have x₀ : x 0 = 0 := abs_eq_zero.mp (le_antisymm (by linarith [abs_nonneg (x 1)]) (abs_nonneg _))
    have x₁ : x 1 = 0 := abs_eq_zero.mp (le_antisymm (by linarith [abs_nonneg (x 0)]) (abs_nonneg _))
    have x₂ : x 2 ≠ 0 := by intro hz; simp [UnitVec,x₀,x₁,hz] at hx
    have hh (i : Index) : g (x 0) (x 1) i = 0 := by
      rw [x₀,x₁]
      have H := congrFun (ho 0 0) i
      simp only [neg_zero,Pi.neg_apply] at H
      linarith
    obtain ⟨i,j,u,v,a,b,_⟩ := step0.1 _ hy
    exact ⟨i,j,u,v,a,b,Or.inr ⟨hh _,hh _,x₂⟩⟩

  obtain ⟨i,j,hi,hj,ha,hb,e⟩ := aux
  by_cases h : x 2 < g (x 0) (x 1) i
  · refine ⟨i,?_,ha⟩
    rw [read,ite_eq_left hi]
    exact sub_pos.mpr h
  refine ⟨j,?_,hb⟩
  rw [read,ite_eq_right hj]
  rcases e with e|⟨a,b,c⟩
  · exact sub_pos.mpr (e.trans_le (le_of_not_gt h))
  exact sub_pos.mpr (by rcases lt_or_gt_of_ne c with u|u <;> linarith)

end Katznelson.Eleven.Charts
end
