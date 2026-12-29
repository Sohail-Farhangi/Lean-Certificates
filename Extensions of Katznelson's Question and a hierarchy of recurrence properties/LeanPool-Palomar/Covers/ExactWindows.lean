module
public import Covers.DeltaWindow
public import Covers.Inside

/-! Both identities (21.1) and (21.2) for the revised, observed windows. -/
@[expose] public section
noncomputable section
namespace Katznelson.ZeroCase.Clock
open Set Filter Topology Function MeasureTheory TopologicalSpace Spin
open Sampler ShortCover Window NilBohr NilBohr.Alweiss NilBohr.Arithmetic
open Lifting.Averaging

variable {X : Set Ω} (C : Record X) (p : C(Spin,Spin)) (M : Margin)



theorem subwindow (i : ℕ) : ∃ j ≥ i, returns C j ⊆ V C p M i := by
  have he := mul_pos M.dpos (err_pos (i+3))
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous p.continuous) (M.δ * err (i+3)) he
  obtain ⟨j,hj,hd⟩ := ((eventually_ge_atTop i).and
    ((err_small.comp (tendsto_add_atTop_nat 3)).eventually (gt_mem_nhds hδ))).exists
  refine ⟨j,hj,fun v hv => ⟨by have := hv.1; omega,?_⟩⟩
  obtain ⟨x,hx,hw⟩ := (observable_max C p v).1
  rw [hw]
  have h := hv.2 ⟨x,hx⟩ 0
  rw [zero_add] at h
  exact hu (h.trans hd)

theorem exact_windows : Windows (V C p M) where
  anti := by
    intro i j hij v hv
    exact ⟨by have := hv.1; omega,hv.2.trans_le (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) M.dpos.le)⟩
  pos i v hv := by have := hv.1; omega
  plus i v hv w hw := by
    refine ⟨by have := hv.1; have := hw.1; omega, (subadd C p v w).trans_lt ?_⟩
    apply (add_lt_add hv.2 hw.2).trans_le
    rw [show i+1+3=i+3+1 by omega,err,pow_succ,err]
    exact le_of_eq (by ring)
  turn t := by
    obtain ⟨b,hb,h⟩ := (windows C).turn t
    choose j hj hs using subwindow C p M
    have ht : Tendsto j atTop atTop := tendsto_atTop_mono hj tendsto_id
    exact ⟨b ∘ j,fun i => hs i (hb _),h.comp ht⟩

theorem equation21_2 (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ u : ℕ → ℤ, (∀ i, u i ∈ V C p M i) ∧
      Tendsto (fun i => z^(1+u i)) atTop (𝓝 1) :=
  (exact_windows C p M).complex_turn z hz

end Katznelson.ZeroCase.Clock
end
