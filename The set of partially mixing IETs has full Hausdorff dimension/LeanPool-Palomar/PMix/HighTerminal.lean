module

public import PMix.InteriorMass
public import PMix.Quiet
public import PMix.ChainGap

/-! # Arbitrary unions of levels and their Fourier rows -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter PMix.Cascade PMix.Cuts PMix.Tower
open scoped Classical Topology
open Real
namespace PMix.Reversal.Chain

variable {n : ℕ} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain x D δ σ h ω)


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
  obtain ⟨L,hl,hl',hL⟩ := (((pinched P.regular).quiet_bound hy hc hC (by positivity)).and
    ((ht.eventually (gt_mem_nhds hb)).and (eventually_gt_atTop 0))).exists
  let τ := D.η/2/D.B^L
  refine ⟨τ,by unfold τ; positivity,?_⟩
  intro p ν _ hg hm
  obtain ⟨ε,he,he'⟩ := interior_mass hm

  filter_upwards [separated P.regular he p,eventually_ge_atTop (p+L)] with N hn hN
  have hsmall := hl p N hN ν hg (apart ε) hn
  have hh : apart ε ⊆ quiet (height A h ω) D.η (D.a/16) (apart ε) N L ∪
      {t | fault (height A h ω) τ t N} := by
    intro t he
    by_cases ht : fault (height A h ω) τ t N
    · exact .inr ht
    exact .inl ⟨he,by rw [backward_weight P.regular ht]; positivity⟩
  have hw := he'.trans_le ((measureReal_mono hh (measure_ne_top _ _)).trans
    (measureReal_union_le _ _))
  linarith only [hw,hsmall.trans_lt hl']

end PMix.Reversal.Chain
