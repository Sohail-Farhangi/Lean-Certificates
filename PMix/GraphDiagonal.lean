module

public import PMix.GraphRect
public import PMix.Alignment
public import Mathlib.MeasureTheory.Measure.Continuity

/-! # The diagonal of a graph limit and shrinking tubes

For a fixed closed tube Portmanteau bounds the whole upper limit.
Only after this do we intersect a decreasing sequence of tubes.
Conversely a graph with positive diagonal mass gives near returns
inside every open tube.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal
namespace PMix

def diagonalMass (ρ : CouplingSpace) : ℝ :=
  (ρ : Measure (ℝ × ℝ)).real (diagonal ℝ)

def closedTube (e : ℝ) := {p : ℝ × ℝ | dist p.2 p.1 ≤ e}

theorem isClosed_closedTube (e : ℝ) : IsClosed (closedTube e) :=
  isClosed_le (continuous_snd.dist continuous_fst) continuous_const

variable {T : ℝ → ℝ} {ρ : CouplingSpace} {q : ℕ → ℕ} {δ : ℕ → ℝ} {r : ℝ}

theorem GraphLimit.attainsNear (h : GraphLimit T ρ) (hT : Measurable T) :
    AttainsNear T (diagonalMass ρ) := by
  obtain ⟨p,hp,hl⟩ := h
  intro b hb e he N
  rcases lt_or_ge b 0 with hneg | hnn
  · exact ⟨N,le_rfl,hneg.trans_le measureReal_nonneg⟩
  let U := {z : ℝ × ℝ | dist z.2 z.1 < e}
  have hu : IsOpen U := isOpen_lt (continuous_snd.dist continuous_fst) continuous_const
  have hsub : diagonal ℝ ⊆ U := by
    rintro ⟨x,y⟩ heq
    change x = y at heq
    change dist y x < e
    rwa [heq, dist_self]
  have hlt : b < (ρ : Measure (ℝ × ℝ)).real U :=
    hb.trans_le (measureReal_mono hsub)
  have hopen := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hl hu
  have hevent := eventually_lt_of_lt_liminf (((ENNReal.ofReal_lt_iff_lt_toReal hnn
    (measure_ne_top _ _)).mpr hlt).trans_le hopen)
  obtain ⟨j,hj,hj'⟩ := ((hp.eventually_ge_atTop N).and hevent).exists
  refine ⟨p j,hj,?_⟩
  rw [graph_apply hT _ hu.measurableSet] at hj'
  exact ((ENNReal.ofReal_lt_iff_lt_toReal hnn (measure_ne_top _ _)).mp hj').trans_le
    (measureReal_mono (show {x | (x, T^[p j] x) ∈ U} ⊆ nearSet T (p j) e from
      fun x h ↦ (show dist (T^[p j] x) x < e from h).le))

theorem graph_closed_tube_lower (hT : Measurable T)
    (hl : Tendsto (fun j ↦ graph T (q j)) atTop (𝓝 ρ))
    (hd : Tendsto δ atTop (𝓝 0)) (hn : r ≤ liminf (nearMass T q δ univ) atTop)
    {e : ℝ} (he : 0 < e) : r ≤ (ρ : Measure (ℝ × ℝ)).real (closedTube e) := by
  by_contra! hnot
  obtain ⟨b,hb',hb⟩ := exists_between hnot
  apply hb'.not_ge
  have hi := eventually_lt_of_lt_liminf (hb.trans_le hn) (nearMass_below T q δ univ)
  have h : ∀ᶠ j in atTop,
      ENNReal.ofReal b ≤ (graph T (q j) : Measure (ℝ × ℝ)) (closedTube e) := by
    filter_upwards [hi, hd.eventually (gt_mem_nhds he)] with j hj he'
    rw [graph_apply hT _ (isClosed_closedTube e).measurableSet,
      ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
    unfold nearMass at hj
    rw [univ_inter] at hj
    exact hj.le.trans (measureReal_mono (show nearSet T (q j) (δ j) ⊆
      {x | (x,T^[q j] x) ∈ closedTube e} from fun _ h ↦ le_trans h he'.le))
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp
    ((le_limsup_of_frequently_le h.frequently).trans
      (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hl (isClosed_closedTube e)))

theorem graph_diagonal_lower (hT : Measurable T)
    (hl : Tendsto (fun j ↦ graph T (q j)) atTop (𝓝 ρ))
    (hd : Tendsto δ atTop (𝓝 0)) (hn : r ≤ liminf (nearMass T q δ univ) atTop) :
    r ≤ diagonalMass ρ := by
  let e : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n
  have hp (n : ℕ) : 0 < e n := pow_pos (by norm_num) n
  have hz : Tendsto e atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hm : Antitone e := antitone_nat_of_succ_le (by
    intro n
    change (1 / 2 : ℝ) ^ (n+1) ≤ (1 / 2 : ℝ) ^ n
    rw [pow_succ]
    have h := hp n
    unfold e at h
    linarith)
  have hm' : Antitone (fun n ↦ closedTube (e n)) :=
    fun _ _ hij _ hx ↦ le_trans hx (hm hij)
  have he : diagonal ℝ = ⋂ n, closedTube (e n) := by
    ext z
    rw [mem_iInter, mem_diagonal_iff]
    constructor
    · intro heq n
      change dist z.2 z.1 ≤ e n
      rw [heq, dist_self]
      exact (hp n).le
    intro hall
    by_contra hne
    obtain ⟨j,hj⟩ := (hz.eventually (gt_mem_nhds (dist_pos.mpr (Ne.symm hne)))).exists
    exact hj.not_ge (hall j)
  apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top (ρ : Measure (ℝ × ℝ))
    (diagonal ℝ))).mp
  rw [he, hm'.measure_iInter
    (fun n ↦ (isClosed_closedTube (e n)).measurableSet.nullMeasurableSet)
    ⟨0, measure_ne_top _ _⟩]
  exact le_iInf fun n ↦ (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr
    (graph_closed_tube_lower hT hl hd hn (hp n))

theorem AttainsNear.exists_graph (h : AttainsNear T r) (hT : MeasurePreserving T μ μ) :
    ∃ ρ : CouplingSpace, GraphLimit T ρ ∧ r ≤ diagonalMass ρ := by
  obtain ⟨q,δ,hq,hd,hn⟩ := h.choose
  obtain ⟨ρ,ψ,hψ,hρ,hl⟩ := graph_extract hT hq
  refine ⟨ρ,hρ,graph_diagonal_lower hT.measurable (q := q ∘ ψ) hl (hd.comp hψ.tendsto_atTop)
    (hn.trans ?_)⟩
  exact hψ.tendsto_atTop.liminf_le_liminf_comp (u := nearMass T q δ univ)
    (isCoboundedUnder_ge_of_le _ (x := μ.real univ)
      fun _ ↦ measureReal_mono inter_subset_left) (nearMass_below _ _ _ _)

end PMix
