module
public import Revision.Orbital
public import Katznelson.Signal

/-! Cauchy–Schwarz bound on the total phase error, relative to orbital energy. -/
@[expose] public section
noncomputable section
namespace Katznelson.CentralShift
open Finset


variable {G : Type} [Group G] {M d : ℕ} {c : G} {k : ℤ} {F : Fin d → G → ℂ}

def Nonvanishing (F : Fin d → G → ℂ) := ∀ x, ∃ i, F i x ≠ 0

omit [Group G] in
theorem Nonvanishing.pos (h : Nonvanishing F) (x : G) : 0 < power F x := by
  obtain ⟨i,hi⟩ := h x
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ _,pow_pos (norm_pos_iff.mpr hi) _⟩

def signal (F : Fin d → G → ℂ) (x : G) : ℂ := (∑ i, F i x) / (Real.sqrt (power F x) : ℂ)

omit [Group G] in
theorem signal_cont [TopologicalSpace G] (h : Nonvanishing F) (hf : ∀ i, Continuous (F i)) :
    Continuous (signal F) := by
  have hp : Continuous (power F) :=
    continuous_finsetSum _ fun i _ => (hf i).norm.pow 2
  exact (continuous_finsetSum _ (fun i _ => hf i)).div
    (Complex.continuous_ofReal.comp hp.sqrt) fun x =>
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (h.pos x)).ne'

theorem signal_peaks (h : Nonvanishing F) (hf : Wave M c k F) (hc : c^M = 1)
    (hd : d ≤ M) (hp : 0 < M) (x : G) : ∃ n < M, 1 ≤ ‖signal F (c^n*x)‖ := by
  obtain ⟨n,hn,hs⟩ := hf.peak hc hd hp x
  refine ⟨n,hn,?_⟩
  rw [signal,norm_div,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    le_div_iff₀ (Real.sqrt_pos.mpr (h.pos _)),one_mul]
  exact (Real.sqrt_le_iff.mpr ⟨norm_nonneg _,hs⟩)

def loss (d M : ℕ) (k : ℤ) (θ : Torus) :=
  ∑ i : Fin d, ‖ch (k+i.val) (root M) - ch 1 θ‖ ^ 2

theorem signal_move (h : Nonvanishing F) (hf : Wave M c k F) (x : G)
    (θ : Torus) {ε : ℝ} (he : 0 < ε) (hs : loss d M k θ < ε^2) :
    ‖signal F (c*x) - ch 1 θ * signal F x‖ < ε := by
  rw [signal,signal,hf.power_eq,← mul_div_assoc,← sub_div,norm_div,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),div_lt_iff₀ (Real.sqrt_pos.mpr (h.pos _)),
    mul_sum,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans_lt
  unfold Wave at hf
  simp_rw [hf,← sub_mul,norm_mul]
  have he' : 0 < ε * √(power F x) := mul_pos he (Real.sqrt_pos.mpr (h.pos x))
  apply lt_of_pow_lt_pow_left₀ 2 he'.le
  rw [mul_pow,Real.sq_sqrt (h.pos x).le]
  exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans_lt (mul_lt_mul_of_pos_right hs (h.pos x))

end Katznelson.CentralShift
end
