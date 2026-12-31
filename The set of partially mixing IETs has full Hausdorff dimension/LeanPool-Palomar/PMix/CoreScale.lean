module

public import PMix.BlockSize
public import PMix.Quiet

/-! # Uniformly large blocks and a fixed amount of intermediate-frequency mass -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter PMix.Cascade
open scoped Classical
namespace PMix.Reversal.Chain

variable {n : ℕ} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain x D δ σ h ω)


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

end PMix.Reversal.Chain
