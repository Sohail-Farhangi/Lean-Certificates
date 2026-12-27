module
public import Revision.Couple
public import Katznelson.Hopf

/-! The central elements in Lemma 17.1 and Lemma 11.1. -/
@[expose] public section
noncomputable section
namespace Katznelson.CentralShift
open Finset
open Tower Spin
open scoped Matrix.Norms.L2Operator

variable {p : ℕ} [NeZero p]

theorem pivot_pow : (pivot p)^(p*(p+1)) = 1 := by
  apply Prod.ext
  · change _ = (1 : SU p)
    rw [show (pivot p ^ (p*(p+1))).1 = centre p ^ (p*(p+1)) from
      map_pow (MonoidHom.fst _ _) (pivot p) _,pow_mul,centre,scalar_pow,one_pow]
  · change _ = (1 : SU (p+1))
    rw [show (pivot p ^ (p*(p+1))).2 = centre (p+1) ^ (p*(p+1)) from
      map_pow (MonoidHom.snd _ _) (pivot p) _,mul_comm p,pow_mul,centre,scalar_pow,one_pow]

theorem pivot_central (g : Twin p) : pivot p * g = g * pivot p := by
  apply Prod.ext <;> simp only [pivot,Prod.fst_mul,Prod.snd_mul,centre,scalar_central]

/-- Lemma 17.1. Both dimensions, the scalar, and a positive exponent
killing it are explicit. -/
theorem lemma17_1 (θ : ℝ) {η : ℝ} (he : 0 < η) :
    ∃ p : ℕ, ∃ _ : NeZero p, 2 ≤ p ∧ (pivot p)^(p*(p+1)) = 1 ∧
      (∀ g, pivot p * g = g * pivot p) ∧
      ∃ w : Twin p → Spin, Continuous w ∧
        ∀ x, dist (w (pivot p * x)) (rot (θ:Torus)*w x) < η := by
  obtain ⟨p,k,hp,hs⟩ := small_loss θ (show 0 < η/16 by positivity)
  have : NeZero p := ⟨by omega⟩
  refine ⟨p,this,hp,pivot_pow,pivot_central,?_⟩
  exact toSpin (terms_nz k) (terms_wave k) pivot_pow (by nlinarith) (by positivity)
    (terms_cont k) θ he hs

theorem lemma11_1 {η : ℝ} (he : 0 < η) :
    ∃ p : ℕ, ∃ _ : NeZero p, 2 ≤ p ∧ (pivot p)^(p*(p+1)) = 1 ∧
      (∀ g, pivot p * g = g * pivot p) ∧
      ∃ V : Twin p → Vec, Continuous V ∧ (∀ g, UnitVec (V g)) ∧
      ∀ g, ∑ j, (V (pivot p * g) j + V g j)^2 ≤ (η/2)^2 := by
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hopf_cont) (η/4) (by positivity)
  obtain ⟨p,hp,hs,ht,hc,w,hw,hw'⟩ := lemma17_1 (1/(↑(4:ℕ):ℝ)) hδ
  refine ⟨p,hp,hs,ht,hc,hopf ∘ w,hopf_cont.comp hw,fun g => hopf_unit _, fun g => ?_⟩
  have h := hd (hw' g)
  rw [← show root 4 = ((1/(↑(4:ℕ):ℝ) : ℝ) : Torus) from rfl,hopf_turn] at h
  apply le_trans (b := ∑ _j : Fin 3, (η/4)^2)
  · refine sum_le_sum fun j _ => ?_
    have h₁ := (dist_le_pi_dist _ _ j).trans h.le
    rw [Real.dist_eq,Pi.neg_apply,sub_neg_eq_add] at h₁
    simpa only [sq_abs,Function.comp_apply] using pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num
  nlinarith

end Katznelson.CentralShift
end
