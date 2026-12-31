module

public import PMix.Pinched

/-! # Every separated pair with few terminal faults falls in a thin slice -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window Filter
namespace PMix.Cascade

variable {k : ℕ} {ι : Type*} {A : ι → Square k} {h : Row k} {δ : ℝ}
    {ω : ℕ → ι} {D : Settings A}

def Initial (H : ℕ → Row k) (η ρ : ℝ) (p : ℕ) (S : Set ℝ) :=
    ∀ᶠ N : ℕ in atTop, ∀ t ∈ S, ρ*↑(N-p) ≤ weight (fault H (η/2) t) p N

theorem separated (r : Regular D δ h ω) {ε : ℝ} (he : 0 < ε) (p : ℕ) :
    Initial (height A h ω) D.η (D.a/16) p {t | |t| ∈ Set.Icc ε (1-ε)} := by
  let H := height A h ω
  obtain ⟨q,hq⟩ := exists_nat_gt (2*p/D.a)
  filter_upwards [r.initial_compact he,eventually_ge_atTop q] with N hn hN
  intro t ht
  have ha : D.a * ↑N < weight (fault H (D.η/2) t) 0 N := by
    have hf := from_hits (H:=H) (fun _ ↦ fault_abs (t:=t) D.rad.le) (Nat.zero_le N)
    rw [Nat.sub_zero] at hf
    exact (hn |t| ht).trans_le hf
  have hb := weight_skip (fault H (D.η/2) t) 0 N p
  rw [zero_add] at hb
  have hc := (div_lt_iff₀ D.frac).mp (hq.trans_le (Nat.cast_le.mpr hN))
  have hd := mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.sub_le N p) : ((N-p:ℕ):ℝ) ≤ N) D.frac.le
  linarith only [ha,hb,hc,hd,mul_nonneg D.frac.le (Nat.cast_nonneg N)]

end PMix.Cascade
