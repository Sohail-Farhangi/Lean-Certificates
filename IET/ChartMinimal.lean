module
public import IET.ChartExtract
public import IET.Live

/-! # Nonempty family of realizable charts; minimization before fixing area -/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
namespace IET.Chart
noncomputable section
open Return Compress OneLetter
open scoped Classical

variable {T : ℝ → ℝ} {ι : Type} [Fintype ι] {L : Layout ι} {r : ι → ℝ}

/-- Minimality over all realized positive roofs, regardless of total area. -/
def Admits (T : ℝ → ℝ) (d : ℕ) :=
  ∃ (κ : Type) (_ : Fintype κ) (P : Layout κ) (u : κ → ℝ),
    Fintype.card κ = d ∧ (∀ i, 0 < u i) ∧ Realized T P u

structure Minimal (T : ℝ → ℝ) (L : Layout ι) (r : ι → ℝ) : Prop where
  pos : ∀ i, 0 < r i
  realized : Realized T L r
  least : ∀ d : ℕ, Admits T d → Fintype.card ι ≤ d

theorem minimal (h : IntervalModel 0 1 uniform T) (ho : Ordinary 0 1 T)
    {f : Lp ℂ 2 uniform} (hl : Live h.preserves f) :
    ∃ (κ : Type) (_ : Fintype κ) (P : Layout κ) (u : κ → ℝ), Minimal T P u := by
  obtain ⟨B,k,S,hB,ha⟩ := samples h ho hl
  obtain ⟨s,hs,⟨M⟩⟩ := limits h hB S
  have he : Realized T (layout M h) (roofs M) :=
    realization M h (ha.comp hs.tendsto_atTop)
  have hn : ∃ d, Admits T d := ⟨_,_,_,_,_,rfl,
    fun i => hB.trans_le (M.roof_lower i.property), he⟩
  obtain ⟨κ,inst,P,u,hd,hp,hu⟩ := Nat.find_spec hn
  exact ⟨κ,inst,P,u,hp,hu,fun d he => hd.le.trans (Nat.find_min' hn he)⟩

theorem branch_tower {B : Base} {s : Set ℝ} {k : ℕ} {d : ℝ}
    (h : Branch T B s k d) (hc : Ioo (1/8 : ℝ) (7/8) ⊆ s) :
    ∃ V : Tower T, V.a = B.a ∧ V.h = k ∧ V.e = d := by
  let u (j : ℕ) := T^[j] (B.coord (1/2)) - B.a*(1/2)
  have hu (z : ℝ) : u 0 + B.a*z = B.coord z := by simp [u,Base.coord]
  have hlev (j : ℕ) (hj : j < k) (z : ℝ) (hz : z ∈ Ioo (1/8 : ℝ) (7/8)) :
      T^[j] (u 0 + B.a*z) = u j + B.a*z := by
    obtain ⟨c,he⟩ := h.level j hj.le
    rw [hu,he z (hc hz)]
    unfold u
    rw [he _ (hc ⟨by norm_num,by norm_num⟩)]
    unfold Base.coord
    ring
  refine ⟨⟨B.J,B.a,B.pos,k,u,d,hlev,?_,?_,?_,?_⟩,rfl,rfl,rfl⟩
  · intro j hj z hz
    rw [← hlev j hj z hz,hu]
    exact Ioo_subset_Ico_self ((h.first z (hc hz)).reg _ hj).1
  · intro z hz
    rw [hu]
    exact (h.first z (hc hz)).hit
  · intro j hj hj' z hz
    rw [hu]
    exact (h.first z (hc hz)).avoids j hj hj'
  · intro z hz
    rw [hu,hu]
    exact h.shift z (hc hz)

theorem approximants (h : Realized T L r) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n ∧ ε n < 1/8) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ n, Nonempty (Approx T L r (ε n)) := by
  let ε (n : ℕ) := (1/((n:ℝ)+1))/16
  refine ⟨ε, ?_, ?_, fun n => h _ (by unfold ε; positivity)⟩
  · intro n
    unfold ε
    have hh : 1 / ((n:ℝ)+1) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact ⟨by positivity,by linarith⟩
  · simpa [ε] using tendsto_one_div_add_atTop_nhds_zero_nat.div_const (16:ℝ)

theorem approx_tendsto {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) {u : ℕ → ℝ} {v : ℝ}
    (hu : ∀ n, |u n - v| ≤ ε n) : Tendsto u atTop (𝓝 v) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hd
  filter_upwards [hε.eventually (gt_mem_nhds hd)] with n hn
  rw [Real.dist_eq]
  exact (hu n).trans_lt hn

theorem Realized.narrow (h : Realized T L r) (hp : ∀ i, 0 < r i)
    {f : Lp ℂ 2 uniform} {ht : MeasurePreserving T uniform uniform}
    (hl : Live ht f) (i : ι) : L.w i < 1 := by
  by_contra! h₀
  obtain ⟨hx,hx'⟩ := L.domain i
  obtain ⟨hy,hy'⟩ := L.target i
  have he : L.y i - L.x i = 0 := by linarith
  obtain ⟨ε,he',hε,ha⟩ := approximants h
  let D (n : ℕ) := (ha n).some
  have hc (n : ℕ) : Ioo (1/8 : ℝ) (7/8) ⊆ L.core i (ε n) :=
    Ioo_subset_Ioo (by linarith [(he' n).2]) (by linarith [(he' n).2])
  choose V hv ht' hd using fun n => branch_tower ((D n).good i) (hc n)
  refine no_towers hl V ?_ ?_ (hp i) ?_
  · simp_rw [hv]
    exact squeeze_zero (fun n => (D n).B.pos.le) (fun n => (D n).small) hε
  · simp_rw [hd]
    rw [← he]
    exact approx_tendsto hε (fun n => (D n).horiz i)
  · simp_rw [hv,ht']
    exact approx_tendsto hε (fun n => (D n).time i)

theorem Minimal.two (h : Minimal T L r)
    {f : Lp ℂ 2 uniform} {ht : MeasurePreserving T uniform uniform}
    (hl : Live ht f) : 2 ≤ Fintype.card ι := by
  have hn := h.realized.narrow h.pos hl
  by_contra! he
  have hsum := L.sum
  have hh : (∑ i, L.w i) < 1 := by
    rcases isEmpty_or_nonempty ι with h₁|h₁
    · simp
    have hh := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := ι))
      (fun i _ => hn i)
    have hc : Fintype.card ι = 1 := by have := Fintype.card_pos (α := ι); omega
    simpa [hc] using hh
  exact hh.ne hsum

end
end IET.Chart
