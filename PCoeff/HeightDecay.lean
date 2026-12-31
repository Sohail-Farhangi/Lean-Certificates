module

public import PCoeff.ImproveFloor

/-! # Geometric loss of unclaimed cone volume -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Speed
open PMix.Rauzy Matrix Finset
open scoped Matrix
variable {k N : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {W l : List (Arrow (Fin k))} {x y : Fin k → ℝ} {M D K B m : ℝ}


variable {ρ : ℝ}

structure Decay (r : Rows (Fin k)) (W : List (Arrow (Fin k))) (D ρ : ℝ) : Prop where
  growth : 1 < D
  ratio : ρ ∈ Set.Ioo (0:ℝ) 1
  floor : ∀ n : ℕ, ∀ M B, 0 < M → D^n*M ≤ B →
    Floor r W B (total k - ρ^n*(total k+1)) M

theorem total_nn (k : ℕ) : 0 ≤ total k := measureReal_nonneg

theorem decay_exists [NeZero k] (H : Arena r N) (hW : Walk r W r) :
    ∃ D ρ, Decay r W D ρ := by
  obtain ⟨D,ρ,hD,hρ,h⟩ := improve_floor H hW
  have hd := zero_lt_one.trans hD
  refine ⟨D,ρ,hD,hρ,?_⟩
  intro n
  induction n with
  | zero =>
    intro M B _ _ p _ x hx _
    simp only [pow_zero,one_mul]
    exact (show total k - (total k + 1) ≤ 0 by linarith).trans (hx.weight_nonneg _)
  | succ n ih =>
    intro M B hm hB
    rw [pow_succ,mul_assoc] at hB
    have hu := ih _ _ (mul_pos hd hm) hB
    have h₀ := add_pos_of_nonneg_of_pos (total_nn k) zero_lt_one
    have h₁ := sub_lt_self (total k) (mul_pos (pow_pos hρ.1 n) h₀)
    have hh := h _ _ _ h₁ hm ((le_mul_of_one_le_left (mul_pos hd hm).le
      (one_le_pow₀ hD.le)).trans hB) hu
    rw [pow_succ']
    rw [sub_sub_cancel,← mul_assoc] at hh
    exact hh

theorem visible_open (hW : Walk r W r) : IsOpen (visible r W B p x) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro z ⟨l,h,hz,hb⟩
  exact ⟨raw (l++W),fun _ hy ↦ ⟨l,h,hy,hb⟩,(h.append hW).raw_open,hz⟩

theorem Decay.tail (h : Decay r W D ρ) (hW : Walk r W r) (hp : Reach r p)
    (n : ℕ) (hb : D^n ≤ B) :
    volume.real (cap (1 : Fin k → ℝ) \ visible r W B p 1) ≤ ρ^n*(total k+1) := by
  have hx : Tall (1 : Fin k → ℝ) := fun _ ↦ le_rfl
  have hw := h.floor n 1 B zero_lt_one (by simpa using hb) p hp 1 hx (fun _ ↦ le_rfl)
  simp only [weight,Pi.one_apply,Finset.prod_const_one,one_mul] at hw
  have he := measureReal_inter_add_sdiff (visible_open (B:=B) (p:=p) (x:=1) hW).measurableSet
    hx.cap_finite
  unfold total at *
  linarith only [hw,he]

end Speed

end PMix.Fixed
