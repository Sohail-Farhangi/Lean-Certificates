module

public import PMix.ProbeScale
public import PMix.BlockFault
public import PMix.EventLaw

/-! # A terminal fault of uniform size from one variable-lag test -/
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
  obtain ⟨L,hl,hl',hL⟩ := (((pinched P.regular).quiet_bound hy hc hC (by positivity)).and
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
    exact .inl ⟨he,by rw [backward_weight P.regular ht]; positivity⟩
  have hw := he'.trans ((measureReal_mono hh (measure_ne_top _ _)).trans
    (measureReal_union_le _ _))
  linarith only [hw,hm.trans_lt hl']

end PMix.Reversal.Chain
