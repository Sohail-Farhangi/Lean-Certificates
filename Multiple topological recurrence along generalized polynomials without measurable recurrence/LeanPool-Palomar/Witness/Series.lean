module
public import Witness.Entire
/-! Descending the resonant series to the circle. -/
@[expose] public section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

variable {T : ℕ → Tile} {e : ℕ → ℝ} {W : Words T e} {P : ℕ → ℕ} {a b : C1}
namespace Score
variable (D : Score W P a b)

def term (j : ℕ) (x : C1) : ℝ :=
  (W j).w.atom (D.q j) (x+a) - (W j).w.atom (D.q j) x

def complexTerm (j : ℕ) := (W j).w.cob (D.q j) a

def phi (x : C1) := ∑' j, D.term j x

theorem on_real (j : ℕ) (t : ℝ) : (D.complexTerm j t).re = D.term j (wrap t) :=
  (W j).w.cob_real _ _ _

theorem disk (j : ℕ) (z : ℂ) (hz : ‖z‖ ≤ (j:ℝ)+1) : ‖D.complexTerm j z‖ ≤ e j := by
  have h : ‖D.complexTerm j z‖ * ((D.M j:ℝ)+1) < e j :=
    (lt_div_iff₀ (by positivity)).mp (D.small j z hz)
  nlinarith [mul_nonneg (norm_nonneg (D.complexTerm j z))
    (Nat.cast_nonneg (α := ℝ) (D.M j))]

theorem term_bound (j : ℕ) (x : C1) : ‖D.term j x‖ ≤ e j := by
  have hz : ‖(rep x:ℂ)‖ ≤ (j:ℝ)+1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,rep_norm]
    linarith [half_bound x,Nat.cast_nonneg (α := ℝ) j]
  have hh := (Complex.abs_re_le_norm _).trans (D.disk j _ hz)
  rw [Real.norm_eq_abs,← rep_wrap x,← D.on_real]
  exact hh

theorem summable (he : Summable e) (x : C1) : Summable (fun j => D.term j x) :=
  Summable.of_norm_bounded he (fun i => D.term_bound i x)

theorem continuous (he : Summable e) : Continuous D.phi := by
  exact continuous_tsum (fun j => (show Continuous (D.term j) by unfold term; fun_prop)) he
    D.term_bound

theorem analytic (he : Summable e) (t : ℝ) :
    AnalyticAt ℝ (fun t => D.phi (wrap t)) t := by
  obtain ⟨hh,hs⟩ := entire_series D.complexTerm (fun j => (W j).w.cob_diff _ _) he D.disk
  apply (real_analytic hh t).congr
  exact .of_forall fun x => by
    dsimp only [phi]
    rw [Complex.re_tsum (hs (x:ℂ))]
    exact tsum_congr fun j => D.on_real j x
end Score
end Witness.Torus
