module
public import Revision.XNInverse
public import Revision.XNCompose

/-! Signed integer-valued polynomials. A positive iterate uses the given niltranslation and a negative iterate uses its inverse. -/
@[expose] public section
noncomputable section
namespace Katznelson.Revised.PolynomialReturns
open Finset
open Set Filter Topology Function
open TopologicalSpace

open NilBohr Arithmetic NilSystems Polynomial

def Centered (p : ℤ → ℤ) : Prop :=
  ∃ q : ℝ[X], q.eval 0 = 0 ∧ ∀ n : ℤ, q.eval (n:ℝ) = (p n:ℝ)

open TopologicalReturnTimes
variable {Y : Type} [TopologicalSpace Y] {T : Y ≃ₜ Y} {y : Y} {V : Set Y}

theorem signed (ht : IsNil Y T) (ho : IsOpen V) (hy : y ∈ V)
    {p : ℤ → ℤ} (hp : Centered p) :
    {r : ℕ | (T ^ p r) y ∈ V} ∈ arithmeticFilter := by
  obtain ⟨q,hq,he⟩ := hp
  have hm : NilTest (returnTimes T y V) := ⟨Y,_,T,ht,y,V,ho,hy,Set.Subset.rfl⟩
  have hn : NilTest (returnTimes (T⁻¹ : Y ≃ₜ Y) y V) := ⟨Y,_,_,inverse ht,y,V,ho,hy,Set.Subset.rfl⟩
  filter_upwards [natural hm.mem q hq,natural hn.mem (-q) (by simp [hq])] with r h₁ h₂
  have hh : q.eval (r:ℝ) = (p r:ℝ) := by simpa only [Int.cast_natCast] using he r
  by_cases hz : p r = 0
  · rwa [hz,zpow_zero,Homeomorph.one_apply]
  obtain ⟨m,h|h⟩ := Int.eq_nat_or_neg (p r)
  · rw [h] at hh ⊢
    simpa only [← Paper.at_nat,Paper.action] using
      (h₁ m (by omega) (by simpa only [Int.cast_natCast] using hh)).2
  rw [h] at hh ⊢
  rw [rev]
  exact (h₂ m (by omega) (by simp only [eval_neg,hh,Int.cast_neg,Int.cast_natCast,neg_neg])).2

theorem simultaneous {R : Set ℕ} (hr : NilBohrRecurrent R) (ht : IsNil Y T)
    (ho : IsOpen V) (hy : y ∈ V) {ι : Type} [Finite ι] {p : ι → ℤ → ℤ}
    (hp : ∀ i, Centered (p i)) :
    {r : ℕ | r ∈ R ∧ ∀ i, (T ^ p i r) y ∈ V}.Infinite := by
  let B : ι → Set ℕ := fun i => {r | (T ^ p i (r:ℤ)) y ∈ V}
  have hb : (⋂ i, B i) ∈ arithmeticFilter := iInter_mem.mpr (fun i => signed ht ho hy (hp i))
  apply (nil_infinite hr hb).mono
  rintro r ⟨h,h'⟩
  exact ⟨h,fun i => Set.mem_iInter.mp h' i⟩


end Katznelson.Revised.PolynomialReturns
end
