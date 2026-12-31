module

public import PCoeff.LineageBlocks
public import PMix.BlockSize
public import PMix.CoreScale
public import PMix.BlockFault
public import PMix.ClockTransfer
public import PMix.ClockSum

/-! # Faults and the transfer to tower clocks -/
@[expose] public section
noncomputable section

section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter
open scoped Classical
namespace PMix.Lineage.Chain

variable {n : ℕ} {R₀ : Docket n} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain R₀ x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



variable {l : ℕ}


def Fits (p l : ℕ) : Prop := δ * total (height A h ω p) / 8 ≤ l ∧
    ∀ I, 4*l ≤ P.clock p I

theorem fits_often : ∀ᶠ p : ℕ in atTop, ∃ l, P.Fits p l := by
  have ht := (scales_top P.regular).const_mul_atTop P.regular.rich.pos
  filter_upwards [ht.eventually (eventually_ge_atTop 8)] with p hp
  change 8 ≤ δ * total (height A h ω p) at hp
  let S := δ * total (height A h ω p)
  refine ⟨⌊S/4⌋₊,?_,?_⟩
  · change S/8 ≤ _
    linarith only [Nat.lt_floor_add_one (S/4),show 8 ≤ S from hp]
  intro I
  rw [← Nat.cast_le (α:=ℝ),Nat.cast_mul,Nat.cast_ofNat]
  refine le_trans ?_ (P.clock_below p I)
  change _ ≤ S
  linarith only [Nat.floor_le (show 0 ≤ S/4 by linarith [show 8 ≤ S from hp])]

theorem fits_pos (hl : P.Fits p l) : 0 < l :=
  Nat.cast_pos.mp ((div_pos (mul_pos P.regular.rich.pos (P.regular.at_height p).pos)
    (by norm_num : (0:ℝ)<8)).trans_le hl.1)

theorem fits_small (hl : P.Fits p l) (I : Fin (n+2)) : l ≤ P.clock p I := by
  have := hl.2 I
  omega

theorem fits_mass (hl : P.Fits p l) (I : Fin (n+2)) :
    δ*σ/8 ≤ μ.real (P.blockSet p I l) := by
  rw [P.block_mass (P.fits_small hl I)]
  have h₁ := mul_le_mul_of_nonneg_right hl.1 ((P.level p).positive I).le
  have h₂ := mul_le_mul_of_nonneg_left ((P.level p).inside I)
    (mul_pos P.regular.rich.pos (P.regular.at_height p).pos).le
  have h₃ := mul_le_mul_of_nonneg_left ((P.level p).area_le P.norm (P.regular.at_height p))
    (mul_pos P.regular.rich.pos P.positive).le
  linarith only [h₁,h₂,h₃]

theorem core_mass (hl : P.Fits p l) (I : Fin (n+2)) :
    δ*σ/128 ≤ (P.blockLaw p I l).real (core l) := by
  have hh := core_lower _ _ _ (P.fits_pos hl) (P.block_twice (hl.2 I)) (P.filter_pair (hl.2 I))
  rw [event_energy (P.block_meas (P.fits_small hl I))] at hh
  exact le_trans (by linarith only [P.fits_mass hl I]) hh

end PMix.Lineage.Chain
end

section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter PMix.Cascade
open scoped Classical
namespace PMix.Lineage.Chain

variable {n : ℕ} {R₀ : Docket n} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain R₀ x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



variable {l : ℕ}


include P in
theorem fault_wrap (t : ℝ) (i : ℕ)
    (hf : fault (height A h ω) D.η (t-round t) i) :
    fault (height A h ω) (D.η/2) t i := by
  have hg : Grid ((round t:ℝ) • height A h ω i) := by
    refine ⟨fun J ↦ round t * P.clock i J,?_⟩
    ext J
    simp only [Pi.smul_apply,smul_eq_mul,integerRow,Int.cast_mul,Int.cast_natCast,P.clock_eq]
  intro z hz
  have hh := hf _ (hz.sub hg)
  rw [sub_smul,sub_sub_sub_cancel_right] at hh
  exact (half_le_self D.rad.le).trans_lt hh

theorem core_scale (hl : P.Fits p l) (t : ℝ) (ht : t ∈ core l) :
    1/64 ≤ scale (height A h ω) (t-round t) p ∧
      scale (height A h ω) (t-round t) p ≤ 32/δ := by
  have hd := P.regular.rich.pos
  have hs := (Nat.cast_le.mpr (P.fits_small hl 0)).trans (P.clock_high p 0)
  obtain ⟨ha,hb⟩ := core_bounds (P.fits_pos hl) ht
  change 1/64 ≤ Rounding.error t * _ ∧ Rounding.error t * _ ≤ _
  have he : 0 ≤ Rounding.error t := abs_nonneg _
  constructor
  · rw [mul_comm]
    exact ha.trans (mul_le_mul_of_nonneg_right hs he)
  rw [le_div_iff₀ hd]
  linarith only [hb,mul_le_mul_of_nonneg_right hl.1 he]

theorem core_hits :
    ∃ d M : ℕ, ∀ p l N : ℕ, d ≤ p → P.Fits p l → p+M ≤ N →
      ∀ t ∈ core l, (D.a/16) * ↑(N-p) ≤ weight (fault (height A h ω) (D.η/2) t) p N := by
  obtain ⟨d,hd⟩ := P.regular.windows (1/64) (32/δ) (by norm_num)
  obtain ⟨M,hM⟩ := eventually_atTop.mp hd
  refine ⟨d,M,?_⟩
  intro p l N hp hl hN t ht
  obtain ⟨ha,hb⟩ := P.core_scale hl t ht
  have h₁ := hM (N-p) (by omega) p hp _ ha hb
  refine le_trans ?_ (h₁.le.trans (from_hits (P.fault_wrap t) (by omega)))
  exact mul_le_mul_of_nonneg_right (by linarith [D.frac]) (Nat.cast_nonneg _)

end PMix.Lineage.Chain
end

section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter PMix.Cascade
open scoped Classical Topology
open Real
namespace PMix.Lineage.Chain

variable {n : ℕ} {R₀ : Docket n} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain R₀ x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



variable {l : ℕ}


theorem block_fault :
    ∃ τ > 0, ∃ d M : ℕ, ∀ p l N : ℕ, d ≤ p → P.Fits p l → p+M ≤ N → ∀ I,
      δ*σ/256 < (P.blockLaw p I l).real {t | fault (height A h ω) τ t N} := by
  obtain ⟨c,C,hc,hC,hg⟩ := P.block_grid
  obtain ⟨d,M,hM⟩ := P.core_hits
  have ha := D.frac
  have hy := D.rad
  have hB := D.two
  have hd := P.regular.rich.pos
  have hs := P.positive
  let q := exp (-(c*(D.a/16)/4))
  have hq : q < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  have ht : Tendsto (fun L : ℕ ↦ q^L/(1-q)*C) atTop (𝓝 0) := by
    simpa only [zero_div,zero_mul] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le hq).div_const (1-q)).mul_const C
  obtain ⟨L,hl,hl',hL⟩ := (((Lineage.pinched P.regular).quiet_bound hy hc hC (by positivity)).and
    ((ht.eventually (gt_mem_nhds (show 0 < δ*σ/256 by positivity))).and
      (eventually_gt_atTop 0))).exists
  let τ := D.η/2/D.B^L
  refine ⟨τ,by unfold τ; positivity,d,M+L,?_⟩
  intro p l N hp hf hN I
  have hm := hl p N (by omega) _ (hg _ _ (P.fits_small hf) I)
    (core l) (hM p l N hp hf (by omega))

  have hh : core l ⊆ quiet (height A h ω) D.η (D.a/16) (core l) N L ∪
      {t | fault (height A h ω) τ t N} := by
    intro t he
    by_cases ht : fault (height A h ω) τ t N
    · exact .inr ht
    exact .inl ⟨he,by rw [Lineage.backward_weight P.regular ht]; positivity⟩
  have hw := (P.core_mass hf I).trans ((measureReal_mono hh (measure_ne_top _ _)).trans
    (measureReal_union_le _ _))
  linarith only [hw,hm.trans_lt hl']

end PMix.Lineage.Chain
end

section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Cuts
open MeasureTheory Filter
open scoped Classical
namespace PMix.Lineage.Chain

variable {n : ℕ} {R₀ : Docket n} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain R₀ x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}





theorem clock_transfer (C : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ p q : ℕ,
      2 * total (height A h ω p) ≤ (q:ℝ) → (q:ℝ) ≤ C * total (height A h ω p) →
      ∀ f : ℝ → ℝ, (P.level p).Names f → ∀ I,
        μ.real (failAt (exchange R₀.π (R₀.strip x)) f (P.clock p I)) ≤
          K * μ.real (failAt (exchange R₀.π (R₀.strip x)) f q) := by
  obtain ⟨N,hN,hs⟩ := P.short_blocks C
  obtain ⟨d,hd⟩ := P.common
  obtain ⟨e,he⟩ := P.depth C
  let r := fraction D δ σ (e+d)
  have hr : 0 < r := by
    have hδ := P.regular.rich.pos
    have hσ := P.positive
    have hb := D.two
    unfold r fraction
    positivity
  refine ⟨2*N/r,by positivity,?_⟩
  intro p q hlo hhi f hf I
  have hc := P.stable hd (he p q hhi) hf
  obtain ⟨b,hg,hu⟩ := hs p q hhi
  have hm : 0 < P.mesh p := ((P.level p).positive 0).trans_le ((P.level p).le_total 0)
  have hh := Cuts.Clock.count hg (mul_pos hr hm).le hu ((P.level p).inside_unit P.norm) hc
  refine ((P.level p).transfer P.norm ((P.level p).name_clock hf)
    (P.no_connections p) (P.all_fit hlo) I).trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ hr]
  unfold mesh at hh
  linarith only [hh]

end PMix.Lineage.Chain
end

section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter PMix.Cascade PMix.Cuts
open scoped Classical
namespace PMix.Lineage.Chain

variable {n : ℕ} {R₀ : Docket n} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain R₀ x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



variable {l : ℕ}


theorem flare_cover {τ : ℝ} (ht : 0 < τ) (N : ℕ) :
    {t | fault (height A h ω) τ t N} ⊆ ⋃ I ∈ univ, flare (P.clock N I) τ := by
  intro t he
  by_contra hh
  apply away_of_small_phase ht he
  intro I
  change dist (Tower.phase (t * height A h ω N I)) 1 < τ
  rw [← P.clock_eq]
  exact lt_of_not_ge fun hi ↦ hh (Set.mem_iUnion₂.mpr ⟨I,mem_univ _,hi⟩)

theorem cost_sum {τ : ℝ} (ht : 0 < τ) (N : ℕ) {E : Set ℝ} (he : MeasurableSet E) :
    τ^2 * (law (rep R₀.π (R₀.norm P.norm)) (event E)).real
      {t | fault (height A h ω) τ t N} ≤
    ∑ J, μ.real (failAt (exchange R₀.π (R₀.strip x)) (flag E) (P.clock N J)) := by
  have hh := P.flare_cover ht N
  refine (mul_le_mul_of_nonneg_left ((measureReal_mono hh (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le _ _)) (sq_nonneg τ)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun J _ ↦ ?_
  rw [← fail_cost R₀.π (R₀.norm P.norm) he]
  exact flare_bound _ _ _ ht

theorem block_name (hl : l ≤ P.clock p I) :
    (P.level p).Names (flag (P.blockSet p I l)) := by
  intro J u hu y hy z hz
  have hm : ∀ b ∈ (P.level p).floorSet J u,
      b ∈ P.blockSet p I l ↔ J = I ∧ u < l := by
    intro b hb
    constructor
    · intro he
      obtain ⟨a,ha,hb'⟩ := Set.mem_iUnion₂.mp he
      have h₀ := (P.level p).path.level_disjoint R₀.valid (P.level p).cut hu
        ((mem_range.mp ha).trans_le hl)
      have he : (J,u) = (I,a) := by
        by_contra hn
        exact Set.disjoint_left.mp (h₀ hn) hb hb'
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact ⟨rfl,mem_range.mp ha⟩
    rintro ⟨rfl,h⟩
    exact Set.mem_iUnion₂.mpr ⟨u,mem_range.mpr h,hb⟩
  simp only [flag,Set.indicator,hm y hy,hm z hz]

end PMix.Lineage.Chain
end
