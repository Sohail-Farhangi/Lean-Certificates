module
public import Covers.Obstruct
public import Revision.XDWBounds

/-! The maximum displacement on the observed quaternion words. -/
@[expose] public section
noncomputable section
namespace Katznelson.ZeroCase.Clock
open Set Filter Topology Function MeasureTheory TopologicalSpace Spin
open Sampler ShortCover Window NilBohr NilBohr.Alweiss NilBohr.Arithmetic
open Lifting.Averaging

variable {X : Set Ω} (C : Record X) (p : C(Spin,Spin)) (M : Margin)

def delta (_C : Record X) (p : C(Spin,Spin)) (v : ℤ) : ℝ :=
  sSup (Set.range fun z : X × ℤ => dist (p (z.1.val (z.2+v))) (p (z.1.val z.2)))

theorem observable_max (v : ℤ) :
    (∃ x ∈ X, delta C p v = dist (p (x v)) (p (x 0))) ∧
    ∀ x ∈ X, ∀ i : ℤ, dist (p (x (i+v))) (p (x i)) ≤ delta C p v := by
  obtain ⟨x,hx,hm⟩ := C.closed.isCompact.exists_isMaxOn C.nonempty
    (((p.continuous.comp (continuous_apply v)).dist (p.continuous.comp (continuous_apply 0))).continuousOn)
  have hu (y : Ω) (hy : y ∈ X) (i : ℤ) : dist (p (y (i+v))) (p (y i)) ≤ dist (p (x v)) (p (x 0)) := by
    have h : dist (p (y (v+i))) (p (y (0+i))) ≤ dist (p (x v)) (p (x 0)) := hm (C.inv i hy)
    rwa [zero_add,add_comm v] at h
  have e : delta C p v = dist (p (x v)) (p (x 0)) := by
    apply IsGreatest.csSup_eq
    constructor
    · exact ⟨(⟨x,hx⟩,0),by simp⟩
    rintro _ ⟨z,rfl⟩
    exact hu z.1 z.1.property z.2
  exact ⟨⟨x,hx,e⟩,fun y hy i => (hu y hy i).trans e.ge⟩



theorem revised_set :
    times C p M = {t : ℕ | 0 < t ∧ delta C p (t-5:ℤ) < M.δ/2} := by
  ext t
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    obtain ⟨x,hx,he⟩ := (observable_max C p (t-5)).1
    rw [he]
    have hh := h _ (C.inv (-5) hx)
    change dist (p (x (t + (-5:ℤ)))) (p (x (5+(-5)))) < _ at hh
    simpa only [sub_eq_add_neg,add_neg_cancel] using hh
  intro h x hx
  have ht := (observable_max C p (t-5)).2 x hx 5
  rw [show (5:ℤ)+(t-5:ℤ) = t by omega] at ht
  exact ht.trans_lt h

theorem window_limit :
    Tendsto (fun j => sSup ((fun d : ℕ => delta C p (d-1:ℤ)) '' D C j)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hh⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous p.continuous) (ε/2) (half_pos hε)
  filter_upwards [(err_small.comp (tendsto_add_atTop_nat 1)).eventually (gt_mem_nhds hδ)] with j hj
  obtain ⟨d,hd⟩ := (bound C j).2
  obtain ⟨x,_,he⟩ := (observable_max C p (d-1)).1
  have hz : 0 ≤ delta C p (d-1) := dist_nonneg.trans he.ge
  rw [Real.dist_eq,sub_zero,abs_of_nonneg
    (hz.trans (le_csSup ((bound C j).1.image _).bddAbove ⟨d,hd,rfl⟩))]
  refine lt_of_le_of_lt (csSup_le ((bound C j).2.image _) ?_) (half_lt_self hε)
  rintro _ ⟨t,ht,rfl⟩
  obtain ⟨y,hy,he'⟩ := (observable_max C p (t-1)).1
  change delta C p (t-1) ≤ ε/2
  rw [he']
  have hu := (deviation_max C (t-1)).2 y hy 0
  rw [zero_add] at hu
  exact (hh ((hu.trans_lt (Window.last C j t ht)).trans hj)).le

end Katznelson.ZeroCase.Clock
end
