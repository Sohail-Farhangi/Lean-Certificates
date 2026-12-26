module
public import IET.ChartBase
public import IET.ReturnSurvive

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
namespace IET.Chart
noncomputable section
open Return Compress
open scoped Classical

theorem disjoint_limit {x y u v : ℕ → ℝ} {a b c d : ℝ}
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b))
    (hu : Tendsto u atTop (𝓝 c)) (hv : Tendsto v atTop (𝓝 d))
    (hd : ∀ n, Disjoint (Ioo (x n) (y n)) (Ioo (u n) (v n))) :
    Disjoint (Ioo a b) (Ioo c d) := by
  apply disjoint_left.mpr
  intro z hz hw
  obtain ⟨n,h₁,h₂,h₃,h₄⟩ := ((hx.eventually (gt_mem_nhds hz.1)).and
    ((hy.eventually (lt_mem_nhds hz.2)).and ((hu.eventually (gt_mem_nhds hw.1)).and
    (hv.eventually (lt_mem_nhds hw.2))))).exists
  exact disjoint_left.mp (hd n) (show z ∈ _ from ⟨h₁,h₂⟩) ⟨h₃,h₄⟩

variable {T : ℝ → ℝ} {ι : Type} [Fintype ι] {b : ℝ} {S : ℕ → Sample T ι b}
    (L : Limit S)

def layout (h : IntervalModel 0 1 uniform T) :
    Layout {i : ι // 0 < L.w i} where
  x i := L.x i.val
  y i := L.y i.val
  w i := L.w i.val
  pos i := i.property
  sum := by
    rw [← L.sum]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => 0 < L.w i) L.w]
    have hz (i : {i : ι // ¬ 0 < L.w i}) : L.w i.val = 0 :=
      le_antisymm (le_of_not_gt i.property) (L.nonneg i.val)
    simp only [hz, Finset.sum_const_zero, add_zero]
  domain i := L.domain _
  target i := L.target _
  disjoint := fun i j hij => disjoint_limit (L.tx _) ((L.tx _).add (L.tw _))
    (L.tx _) ((L.tx _).add (L.tw _))
    (fun n => (S n).disjoint (show i.val ≠ j.val from fun e => hij (Subtype.ext e)))
  disjoint_image := fun i j hij => disjoint_limit (L.ty _) ((L.ty _).add (L.tw _))
    (L.ty _) ((L.ty _).add (L.tw _))
    (fun n => (S n).disjoint_image h (show i.val ≠ j.val from fun e => hij (Subtype.ext e)))

def sampleBase (V : Sample T ι b) : Base :=
  ⟨V.u,V.size,V.pos,V.hu,by unfold Sample.size; linarith [V.hv]⟩

omit [Fintype ι] in
theorem sample_branch (V : Sample T ι b) (i : ι) {s : Set ℝ}
    (hs : s ⊆ Ioo (V.x i) (V.x i + V.width i)) :
    Branch T (sampleBase V) s (V.height i) (V.y i - V.x i) := by
  have hm (z : ℝ) (hz : z ∈ s) := (V.coord_mem i z).mpr (hs hz)
  have he : (sampleBase V).J = Ioo V.u V.v := by
    simp [Base.J, sampleBase, Sample.size]
  constructor
  · rw [he]
    exact fun z hz => V.D.first _ (V.mem i) _ (hm z hz)
  · intro j hj
    obtain ⟨d,hd⟩ := V.D.level _ (V.mem i) _ hj
    exact ⟨d,fun z hz => hd _ (hm z hz)⟩
  exact fun z hz => V.translation i (hs hz)

def roofs (i : {i : ι // 0 < L.w i}) := L.A i.val / L.w i.val

theorem realization (h : IntervalModel 0 1 uniform T)
    (ha : Tendsto (fun n => (S n).size) atTop (𝓝 0)) :
    Realized T (layout L h) (roofs L) := by
  intro ε hε
  have hgood (i : {i : ι // 0 < L.w i}) : ∀ᶠ n in atTop,
      |(S n).size * (S n).height i.val - roofs L i| ≤ ε ∧
      |((S n).y i.val - (S n).x i.val) - (L.y i.val - L.x i.val)| ≤ ε ∧
      (layout L h).core i ε ⊆ Ioo ((S n).x i.val) ((S n).x i.val + (S n).width i.val) := by
    have hx := (L.tx i.val).eventually
      (gt_mem_nhds (show L.x i.val < L.x i.val + ε by linarith))
    have hw := ((L.tx i.val).add (L.tw i.val)).eventually
      (lt_mem_nhds (show L.x i.val + L.w i.val - ε < L.x i.val + L.w i.val by linarith))
    filter_upwards [Metric.tendsto_nhds.mp (L.roof i.property) ε hε,
      Metric.tendsto_nhds.mp ((L.ty i.val).sub (L.tx i.val)) ε hε,hx,hw]
      with n hn hd hl hu
    rw [Real.dist_eq] at hn hd
    exact ⟨hn.le,hd.le,Ioo_subset_Ioo hl.le hu.le⟩
  obtain ⟨n,hn,hh⟩ := ((ha.eventually (gt_mem_nhds hε)).and (eventually_all.mpr hgood)).exists
  exact ⟨sampleBase (S n), fun i => (S n).height i.val,
    fun i => (S n).y i.val - (S n).x i.val, hn.le,
    fun i => (hh i).1, fun i => (hh i).2.1, fun i => sample_branch _ _ (hh i).2.2⟩

end
end IET.Chart
