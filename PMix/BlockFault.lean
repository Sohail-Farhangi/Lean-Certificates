module

public import PMix.CoreScale

/-! # Uniformly large blocks and a fixed amount of intermediate-frequency mass -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter PMix.Cascade
open scoped Classical Topology
open Real
namespace PMix.Reversal.Chain

variable {n : ℕ} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain x D δ σ h ω)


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
  obtain ⟨L,hl,hl',hL⟩ := (((pinched P.regular).quiet_bound hy hc hC (by positivity)).and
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
    exact .inl ⟨he,by rw [backward_weight P.regular ht]; positivity⟩
  have hw := (P.core_mass hf I).trans ((measureReal_mono hh (measure_ne_top _ _)).trans
    (measureReal_union_le _ _))
  linarith only [hw,hm.trans_lt hl']

end PMix.Reversal.Chain
