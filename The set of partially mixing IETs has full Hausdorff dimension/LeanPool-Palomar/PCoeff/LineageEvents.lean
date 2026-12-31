module

public import PCoeff.LineageScales
public import PMix.SelectedLevels
public import PMix.SignalRows
public import PMix.EventRows
public import PMix.EventLaw
public import PMix.ProbeFault
public import PMix.HighTerminal

/-! # Masked events and terminal separations -/
@[expose] public section
noncomputable section

section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter PMix.Cascade PMix.Cuts PMix.Tower
open scoped Classical
namespace PMix.Lineage.Chain

variable {n : ℕ} {R₀ : Docket n} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain R₀ x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



variable {l : ℕ}


variable {E : Set ℝ}


def selected (E : Set ℝ) (q : ℕ) := univ.sigma (fun J ↦ P.sieve E q J)
def slotSet (q : ℕ) (b : Σ _ : Fin (n+2), ℕ) := (P.level q).floorSet b.1 b.2

theorem sel_lt {b : Σ _ : Fin (n+2), ℕ} (hb : b ∈ P.selected E q) :
    b.2 < P.clock q b.1 := P.in_sieve (mem_sigma.mp hb).2

theorem sel_cover (hs : E ⊆ Set.Ico 0 1) (he : (P.level q).Names (flag E)) :
    E = ⋃ b ∈ P.selected E q, P.slotSet q b := by
  apply Set.Subset.antisymm
  · intro t ht
    have ht' : t ∈ base x := by rw [base,P.norm.2]; exact hs ht
    obtain ⟨J,v,hv,hy⟩ := (P.level q).path.reach R₀.valid (P.level q).cut ht'
    exact Set.mem_iUnion₂.mpr ⟨⟨J,v⟩,mem_sigma.mpr ⟨mem_univ _,(P.name_mem he hv hy).mpr ht⟩,hy⟩
  exact Set.iUnion₂_subset fun b hb ↦ (mem_filter.mp (mem_sigma.mp hb).2).2

theorem sel_disjoint (E : Set ℝ) (q : ℕ) :
    ∀ b ∈ P.selected E q, ∀ c ∈ P.selected E q, b ≠ c →
      Disjoint (P.slotSet q b) (P.slotSet q c) := by
  rintro ⟨J,u⟩ hu ⟨L,v⟩ hv hn
  refine (P.level q).path.level_disjoint R₀.valid (P.level q).cut
    (P.sel_lt hu) (P.sel_lt hv) ?_
  intro he
  change (J,u) = (L,v) at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  exact hn rfl

theorem recover_selected (hs : E ⊆ Set.Ico 0 1) (he : (P.level q).Names (flag E)) :
    event E =
      ∑ J, ∑ v ∈ P.sieve E q J, rep R₀.π (R₀.norm P.norm) (up (v+0))
        (event ((P.level q).floorSet J 0)) := by
  conv_lhs => rw [P.sel_cover hs he]
  rw [event_sum _ (P.slotSet q) (fun b hb ↦ (P.level q).floor_meas (P.sel_lt hb))
    (P.sel_disjoint E q)]
  unfold selected
  rw [sum_sigma]
  refine sum_congr rfl fun J _ ↦ sum_congr rfl fun v hv ↦ ?_
  exact ((P.level q).move P.norm (P.in_sieve hv)).symm

end PMix.Lineage.Chain
end

section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter PMix.Cascade PMix.Cuts PMix.Tower
open scoped Classical
namespace PMix.Lineage.Chain

variable {n : ℕ} {R₀ : Docket n} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain R₀ x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



variable {l : ℕ}


variable {E : Set ℝ}


def matrixRow (E : Set ℝ) (t : ℝ) (q : ℕ) (J _I : Fin (n+2)) : ℂ :=
    P.signal E t q J / P.clock q J

theorem matrix_entry (E : Set ℝ) (q : ℕ) (t : ℝ) (J I : Fin (n+2)) :
    ∑ v ∈ P.sieve E q J, phase (t*v) =
      (P.clock q J:ℂ) * P.matrixRow E t q J I / ((1:ℕ):ℂ) := by
  have h : (P.clock q J:ℂ) ≠ 0 := by
    exact_mod_cast (show 0 < P.clock q J from P.parts.pos q J).ne'
  rw [Nat.cast_one,div_one,matrixRow,mul_div_cancel₀ _ h]
  rfl

theorem matrix_factor (he : (P.level p).Names (flag E)) {s : ℕ} (hs : p ≤ s) (hq : s ≤ q)
    (t : ℝ) (J : Fin (n+2)) :
    P.matrixRow E t q J =
      ((P.parts.tile hq J).stack (P.parts.pos q J)).push t (P.matrixRow E t s) := by
  funext I
  rw [matrixRow,P.signal_factor he hs hq,sum_div,Stack.push,Finset.sum_apply]
  refine sum_congr rfl fun u _ ↦ ?_
  let W := P.parts.tile hq J
  have h₁ : (P.clock s (W.label u):ℂ) ≠ 0 := by
    exact_mod_cast (show 0 < P.clock s (W.label u) from P.parts.pos _ _).ne'

  have h₂ : (P.clock q J:ℂ) ≠ 0 := by
    exact_mod_cast (show 0 < P.clock q J from P.parts.pos _ _).ne'
  simp only [Stack.term,Tiling.stack,Pi.smul_apply,smul_eq_mul,matrixRow,Complex.ofReal_div,
    Complex.ofReal_natCast]
  unfold W at h₁
  change _ = (P.clock s ((P.parts.tile hq J).label u):ℂ) / P.clock q J * phase (t*u) *
      (P.signal E t s ((P.parts.tile hq J).label u) / P.clock s ((P.parts.tile hq J).label u))
  field_simp

theorem signal_cap (E : Set ℝ) (q : ℕ) :
    Capped (fun t ↦ P.matrixRow E t q) (total (height A h ω q)) δ⁻¹ := by
  have hd := P.regular.rich.pos
  have hs := (P.regular.at_height q).pos
  intro J I
  have hsub : P.sieve E q J ⊆ range (P.clock q J) := filter_subset _ _
  refine ⟨P.sieve E q J,(Nat.cast_le.mpr ((card_le_card hsub).trans_eq
    (card_range _))).trans (P.clock_high q J),fun v hv ↦
      (Nat.cast_le.mpr (P.in_sieve hv).le).trans (P.clock_high _ _),?_⟩
  intro t
  have he : Sampling.poly (P.sieve E q J) (fun _ ↦ 1) t =
      (P.clock q J:ℂ) * P.matrixRow E t q J I := by
    simpa only [Sampling.poly,one_mul,Nat.cast_one,div_one] using P.matrix_entry E q t J I
  rw [he,norm_mul,Complex.norm_natCast,div_eq_mul_inv,← mul_inv,le_inv_mul_iff₀ (mul_pos hd hs)]
  exact mul_le_mul_of_nonneg_right (P.clock_below _ _) (norm_nonneg _)

end PMix.Lineage.Chain
end

section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter PMix.Cascade PMix.Cuts PMix.Tower
open scoped Classical
namespace PMix.Lineage.Chain

variable {n : ℕ} {R₀ : Docket n} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain R₀ x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



variable {l : ℕ}


variable {E : Set ℝ}


def expansion_event (hs : E ⊆ Set.Ico 0 1) (he : (P.level q).Names (flag E)) (t : ℝ) :
    Tower.FloorExpansion (fun j ↦ rep R₀.π (R₀.norm P.norm) (up j)) t
      (event E) (P.matrixRow E t q) where
  initial := 0
  initialHeight := 1
  height_pos := Nat.one_pos
  offset := 0
  height := P.clock q
  bottom := fun J ↦ event ((P.level q).floorSet J 0)
  occ := P.sieve E q
  pulse := (P.level q).pulse P.norm
  area := (P.level q).pulse_area P.norm
  row := fun J ↦ P.matrix_entry E q t J 0
  recover := P.recover_selected hs he

theorem expands_event (hs : E ⊆ Set.Ico 0 1) (he : (P.level p).Names (flag E)) :
    Expands (height A h ω) (P.matrixRow E) p (fun j ↦ rep R₀.π (R₀.norm P.norm) (up j))
      (event E) := by
  intro q hq t
  exact ⟨P.expansion_event hs (P.later_names hq he) t,P.clock_high q,fun x J ↦
    P.matrix_entry E q x J 0⟩

theorem event_factors {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∃ τ b : ℝ, ∀ p : ℕ, ∀ E : Set ℝ, (P.level p).Names (flag E) →
      ∀ t : ℝ, Tower.Factors (P.matrixRow E t) (fault (height A h ω) ε t) p K t τ b := by
  obtain ⟨d,hc⟩ := P.common
  have hb := D.two
  have hd := P.regular.rich.pos
  refine ⟨d+2,ε / D.B ^ d,δ / D.B ^ (d+2),?_⟩
  intro p E he t
  refine ⟨by omega,by positivity,by positivity,?_⟩
  intro s hs q hq J
  exact ⟨_,P.matrix_factor he hs hq t J,fun h hf ↦ P.strict hc hε hq h hf J⟩

end PMix.Lineage.Chain
end

section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter PMix.Cascade PMix.Cuts PMix.Tower
open scoped Classical
namespace PMix.Lineage.Chain

variable {n : ℕ} {R₀ : Docket n} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain R₀ x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



variable {l : ℕ}


variable {E : Set ℝ}


theorem event_grid :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ p : ℕ, ∀ E : Set ℝ, E ⊆ Set.Ico 0 1 →
      (P.level p).Names (flag E) →
      GridEstimate (law (rep R₀.π (R₀.norm P.norm)) (event E))
        (height A h ω) p (D.η/2/2) (1/(2*D.B)) c C := by
  have hη := D.rad
  have hb := D.two
  have hd := P.regular.rich.pos
  obtain ⟨K,τ,b,hf⟩ := P.event_factors (show 0 < D.η/2/2 by positivity)
  have hw : (P.level 0).Names (flag ∅) := by
    intro I u hu y hy z hz
    simp [flag]
  have h₁ := (hf 0 ∅ hw 0).K_pos
  have h₂ := (hf 0 ∅ hw 0).τ_pos
  have h₃ := (hf 0 ∅ hw 0).weight
  refine ⟨lossRate K b τ,pulseCost (Fin (n+2)) b τ *
      gridCost (Fin (n+2)) δ⁻¹ (17+(1/(2*D.B))⁻¹),by unfold lossRate; positivity,
      by unfold gridCost pulseCost; positivity,?_⟩
  intro p E hs he
  have hp := pulse_law (ν:=law (rep R₀.π (R₀.norm P.norm)) (event E)) (turn_meas _) (turn_time _)
    le_rfl (fun j _ ↦ (P.regular.at_height j).pos) (P.expands_event hs he) (hf p E he)
  exact hp.grid (β:=1/(2*D.B)) (by positivity) (by
    rw [div_le_iff₀ (by positivity)]
    linarith) (by unfold pulseCost; positivity)
    (by positivity) (fun s _ ↦ P.total_one s) (law_ae _ _) (fun q _ ↦ P.signal_cap E q)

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



include P in
theorem probe_fault {ε c C : ℝ} (he : 0 < ε) (hc : 0 < c) (hC : 0 ≤ C) :
    ∃ τ > 0, ∀ F G : ℝ, 0 < F → 0 < G → ∃ d M : ℕ,
    ∀ p N : ℕ, d ≤ p → p+M ≤ N → ∀ l j : ℕ,
      F*total (height A h ω p) ≤ l → (j:ℝ) ≤ G*total (height A h ω p) →
      ∀ ν : Measure ℝ, ∀ [IsFiniteMeasure ν],
      GridEstimate ν (height A h ω) p (D.η/2/2) (1/(2*D.B)) c C →
      ε^2/2 ≤ ν.real (Motion.window l j ε) →
      ε^2/4 < ν.real {t | fault (height A h ω) τ t N} := by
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
    ((ht.eventually (gt_mem_nhds (show 0 < ε^2/4 by positivity))).and
      (eventually_gt_atTop 0))).exists
  let τ := D.η/2/D.B^L
  refine ⟨τ,by unfold τ; positivity,?_⟩
  intro F G hf hG
  obtain ⟨d,M,hM⟩ := P.probe_hits he hf hG
  refine ⟨d,M+L,?_⟩
  intro p N hp hN l j hl₁ hj ν _ hg he'
  have hm := hl p N (by omega) _ hg (Motion.window l j ε)
    (hM p N hp (by omega) l j hl₁ hj)
  have hh : Motion.window l j ε ⊆ quiet (height A h ω) D.η (D.a/16) (Motion.window l j ε) N L ∪
      {t | fault (height A h ω) τ t N} := by
    intro t he
    by_cases ht : fault (height A h ω) τ t N
    · exact .inr ht
    exact .inl ⟨he,by rw [Lineage.backward_weight P.regular ht]; positivity⟩
  have hw := he'.trans ((measureReal_mono hh (measure_ne_top _ _)).trans
    (measureReal_union_le _ _))
  linarith only [hw,hm.trans_lt hl']

end PMix.Lineage.Chain
end

section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter PMix.Cascade PMix.Cuts PMix.Tower
open scoped Classical Topology
open Real
namespace PMix.Lineage.Chain

variable {n : ℕ} {R₀ : Docket n} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain R₀ x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



variable {l : ℕ}


variable {E : Set ℝ}



include P in
theorem high_terminal {c C b : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (hb : 0 < b) :
    ∃ τ > 0, ∀ p : ℕ, ∀ ν : Measure ℝ, ∀ [IsFiniteMeasure ν],
      GridEstimate ν (height A h ω) p (D.η/2/2) (1/(2*D.B)) c C →
      2*b < ν.real (Set.Ioo 0 1) → ∀ᶠ N in atTop,
        b < ν.real {t | fault (height A h ω) τ t N} := by
  have ha := D.frac
  have hy := D.rad
  have hB := D.two
  let q := exp (-(c*(D.a/16)/4))
  have hq : q < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  have ht : Tendsto (fun L : ℕ ↦ q^L/(1-q)*C) atTop (𝓝 0) := by
    simpa only [zero_div,zero_mul] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le hq).div_const (1-q)).mul_const C
  obtain ⟨L,hl,hl',hL⟩ := (((Lineage.pinched P.regular).quiet_bound hy hc hC (by positivity)).and
    ((ht.eventually (gt_mem_nhds hb)).and (eventually_gt_atTop 0))).exists
  let τ := D.η/2/D.B^L
  refine ⟨τ,by unfold τ; positivity,?_⟩
  intro p ν _ hg hm
  obtain ⟨ε,he,he'⟩ := interior_mass hm

  filter_upwards [Lineage.separated P.regular he p,eventually_ge_atTop (p+L)] with N hn hN
  have hsmall := hl p N hN ν hg (apart ε) hn
  have hh : apart ε ⊆ quiet (height A h ω) D.η (D.a/16) (apart ε) N L ∪
      {t | fault (height A h ω) τ t N} := by
    intro t he
    by_cases ht : fault (height A h ω) τ t N
    · exact .inr ht
    exact .inl ⟨he,by rw [Lineage.backward_weight P.regular ht]; positivity⟩
  have hw := he'.trans_le ((measureReal_mono hh (measure_ne_top _ _)).trans
    (measureReal_union_le _ _))
  linarith only [hw,hsmall.trans_lt hl']

end PMix.Lineage.Chain
end
