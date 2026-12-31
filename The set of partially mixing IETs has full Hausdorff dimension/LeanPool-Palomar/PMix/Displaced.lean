module

public import PMix.Common
public import PMix.Backward

/-! # From a lattice fault to a strict loss in every row -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Tower
namespace PMix.Reversal.Chain

variable {n : ℕ} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain x D δ σ h ω)


theorem displaced {ε t : ℝ} (he : 0 < ε) {p : ℕ}
    (hf : Cascade.fault (height A h ω) ε t p) (d : ℕ) :
    ∃ I, ε / D.B ^ d < Rounding.error (t * (P.clock (p+d) I : ℝ)) := by
  have hb := D.two
  by_contra! hall
  refine (Cascade.backward (η:=ε) (L:=d) (N:=p+d) P.regular (by omega) (by omega) ?_) hf
  let y := t • height A h ω (p+d)
  intro hh
  let z := integerRow fun I ↦ round (y I)
  apply (hh z ⟨_,rfl⟩).not_ge
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro I
  have hi := hall I
  rw [P.clock_eq,Rounding.error] at hi
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_sub_comm]
  exact hi

theorem clock_high (p : ℕ) (I : Fin (n+2)) :
    (P.clock p I:ℝ) ≤ total (height A h ω p) := by
  rw [P.clock_eq]
  exact single_le_sum (f:=height A h ω p)
    (fun i _ ↦ (P.regular.at_height p).nonneg i) (mem_univ I)

include P in
theorem total_one (p : ℕ) : 1 ≤ total (height A h ω p) :=
  (show (1:ℝ) ≤ P.clock p 0 by exact_mod_cast P.parts.pos p 0).trans (P.clock_high p 0)

theorem weight_lower (p k : ℕ) (I J : Fin (n+2)) :
    δ / D.B^k ≤ P.clock p I / (P.clock (p+k) J:ℝ) := by
  have hp := P.regular.at_height p
  have hq := P.regular.at_height (p+k)
  have hd := P.regular.rich.pos
  have hb := D.two
  have ht := (Stretch.words P.regular.rich.adm D.stretch
    (Window.segment ω p k)).grows _ hp.nonneg
  rw [seg_len,← height_add] at ht
  have hu := (P.clock_high (p+k) J).trans ht
  have hpos : (0:ℝ) < P.clock (p+k) J := by exact_mod_cast P.parts.pos _ _
  rw [div_le_div_iff₀ (by positivity) hpos,P.clock_eq p]
  apply (mul_le_mul_of_nonneg_left hu hd.le).trans
  rw [mul_left_comm,mul_comm (D.B^k)]
  exact mul_le_mul_of_nonneg_right (hp.spread I) (by positivity)

end PMix.Reversal.Chain
