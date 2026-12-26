module
public import IET.ChartStep
public import IET.LocalIterate
public import IET.LocalLayout

/-! # Both winner types at either end -/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
namespace IET.Chart
noncomputable section
open scoped Classical

variable {ι : Type} [Fintype ι] {L : Layout ι} {a b : ι} {left : Bool}

namespace Step


open Compress

theorem covers {x w : ι → ℝ} (h : ∀ᵐ z ∂uniform, z ∈ ⋃ i, Ioo (x i) (x i + w i)) :
    Icc (0:ℝ) 1 ⊆ ⋃ i, Icc (x i) (x i + w i) := by
  have hc : IsClosed (⋃ i, Icc (x i) (x i + w i)) := isClosed_iUnion_of_finite fun _ => isClosed_Icc
  rw [← closure_Ioo zero_ne_one]
  apply closure_minimal _ hc
  intro z hz
  by_contra he
  let U := Ioo (0:ℝ) 1 ∩ (⋃ i, Icc (x i) (x i + w i))ᶜ
  have hp : 0 < volume U :=
    (isOpen_Ioo.inter hc.isOpen_compl).measure_pos volume ⟨z,hz,he⟩
  apply hp.ne'
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp h] with y hy
  rintro ⟨hy',hh⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hy hy')
  exact hh (mem_iUnion.mpr ⟨i,Ioo_subset_Icc_self hi⟩)

theorem ends (L : Layout ι) (left : Bool) :
    ∃ a b : ι, Ends left (L.x a) (L.w a) ∧ Ends left (L.y b) (L.w b) := by
  have he {x : ι → ℝ} (hh : ∀ᵐ z ∂uniform, z ∈ ⋃ i, Ioo (x i) (x i + L.w i))
      (hb : ∀ i, 0 ≤ x i ∧ x i + L.w i ≤ 1) : ∃ i, Ends left (x i) (L.w i) := by
    cases left
    · obtain ⟨i,hi⟩ := mem_iUnion.mp (covers hh (right_mem_Icc.mpr zero_le_one))
      exact ⟨i,by simpa [Ends] using le_antisymm (hb i).2 hi.2⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (covers hh (left_mem_Icc.mpr zero_le_one))
    exact ⟨i,by simpa [Ends] using le_antisymm hi.1 (hb i).1⟩
  obtain ⟨a,ha⟩ := he (x := L.x) L.cover L.domain
  obtain ⟨b,hb⟩ := he (x := L.y) L.cover_dst L.target
  exact ⟨a,b,ha,hb⟩

theorem balanced {P : Layout ι} {C : Base} (I : Induction L P C)
    (top : Bool) (a b : ι) (ht : L.w b < L.w a)
    (he : I.word = words top a b) (hw : ∀ i, C.a * P.w i = cut L.w a b i) :
    I.Balanced := by
  intro i
  rw [he,Finset.mul_sum]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (counts ht top i)
  rw [← hw]
  ring

theorem top_balanced (ht : L.w b < L.w a)
    (hx : Ends left (L.x a) (L.w a)) (hy : Ends left (L.y b) (L.w b)) :
    (top_step ht hx hy).Balanced := by
  apply balanced _ true a b ht rfl
  intro i
  exact mul_div_cancel₀ _ (subbase L left a b ht).pos.ne'

theorem bot_balanced (ht : L.w b < L.w a)
    (hx : Ends left (L.x b) (L.w b)) (hy : Ends left (L.y a) (L.w a)) :
    (bot_step ht hx hy).Balanced := by
  apply balanced _ false a b ht rfl
  intro i
  exact mul_div_cancel₀ _ (subbase L left a b ht).pos.ne'

end Step
end
end IET.Chart
