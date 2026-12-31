module

public import PMix.TracePeriod

/-! # Locating a change by rational observations -/
@[expose] public section
noncomputable section
namespace PMix.Trace
open Set MeasureTheory Filter
open scoped Topology

variable {α : Type*} [TopologicalSpace α] [T1Space α] {f : ℝ → α}

theorem rational_marks (hf : Continuous f) {x y : ℝ} (hlt : x < y) (hne : f x ≠ f y) :
    ∃ a b c : ℚ, Change f a b c := by
  have hn : {t | f t ≠ f y} ∈ 𝓝 x :=
    (isClosed_singleton.isOpen_compl.preimage hf).mem_nhds hne
  obtain ⟨l,u,hx,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp hn
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn hx.1
  have he : f a ≠ f y := hi ⟨ha,ha'.trans hx.2⟩
  have hm : {t | f t ≠ f a} ∈ 𝓝 y :=
    (isClosed_singleton.isOpen_compl.preimage hf).mem_nhds he.symm
  obtain ⟨r,s,hy,hj⟩ := mem_nhds_iff_exists_Ioo_subset.mp hm
  obtain ⟨c,hc,hc'⟩ := exists_rat_btwn hy.2
  obtain ⟨b,hb,hb'⟩ := exists_rat_btwn hc
  exact ⟨a,b,c,ha'.trans (hlt.trans hb),hb',fun t ht ↦
    (show f t ≠ f a from hj ⟨(hy.1.trans hb).trans_le ht.1,ht.2.trans_lt hc'⟩).symm⟩

end PMix.Trace
