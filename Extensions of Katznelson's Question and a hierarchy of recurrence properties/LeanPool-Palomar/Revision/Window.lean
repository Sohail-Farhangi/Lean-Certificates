module
public import Revision.Pulse

/-! Pulse data with arbitrarily small support in circle Haar measure. -/
@[expose] public section
noncomputable section
namespace Katznelson.Square
open Finset
open Set TopologicalSpace Filter Topology Function MeasureTheory
open scoped NNReal ENNReal


structure Window (L : ℕ) (α : Torus) (ε : ℝ≥0∞) where
  U : Set Torus
  small : circleLaw U < ε
  ψ : Torus → ℝ
  cont : Continuous ψ
  bound : ∀ x, |ψ x| ≤ 1
  center : ψ 0 = 1
  inside : ∀ x i, i ≤ L → ψ (x-i • α) ≠ 0 → x ∈ U
  one : ∀ x i j, i ≤ L → j ≤ L → ψ (x-i • α) ≠ 0 → ψ (x-j • α) ≠ 0 → i = j

theorem window (L : ℕ) (α : Torus) (hα : Injective fun n : ℕ => n • α)
    (ε : ℝ≥0∞) (he : 0 < ε) : Nonempty (Window L α ε) := by
  let F := (fun n : ℕ => n • α) '' Set.Iic L
  have hF : F.Finite := (Set.finite_Iic L).image _
  have : NeBot (𝓝[≠] (0:Torus)) := by
    constructor
    intro h
    have ho := (isOpen_singleton_iff_punctured_nhds _).mpr h
    have hcl : IsClopen ({0} : Set Torus) := ⟨isClosed_singleton,ho⟩
    have hu := hcl.eq_univ (Set.singleton_nonempty _)
    have ha : (1:ℕ) • α = (0:ℕ) • α := by
      rw [one_smul,zero_smul]
      exact Set.mem_singleton_iff.mp (show α ∈ ({0}:Set Torus) by rw [hu]; exact Set.mem_univ _)
    exact one_ne_zero (hα ha)
  have hz : circleLaw F = 0 := hF.measure_zero _
  obtain ⟨U,hs,ho,hu⟩ := Set.exists_isOpen_lt_of_lt F ε (hz.trans_lt he)
  obtain ⟨W,hw,hz',hU,hd⟩ := tiny L α hα ho (fun i hi => hs ⟨i,hi,rfl⟩)
  obtain ⟨ψ,h₀,h₁,hb⟩ := exists_continuous_zero_one_of_isClosed hw.isClosed_compl
    (isClosed_singleton (x:=(0:Torus))) (Set.disjoint_left.mpr (by rintro _ h rfl; exact h hz'))
  have hw' {x} (h : ψ x ≠ 0) : x ∈ W := of_not_not fun hn => h (h₀ hn)
  refine ⟨⟨U,hu,ψ,ψ.continuous,fun x => ?_,h₁ (Set.mem_singleton _),?_,?_⟩⟩
  · rw [abs_of_nonneg (hb x).1]
    exact (hb x).2
  · intro x i hi hx
    simpa only [sub_add_cancel] using hU _ (hw' hx) i hi
  exact fun x i j hi hj hx hy => hd _ _ (hw' hx) (hw' hy) i hi j hj
    (by rw [sub_add_cancel,sub_add_cancel])

end Katznelson.Square
end
