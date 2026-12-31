module

public import PMix.RawColumns

/-! # Normalized rows factor by the actual physical stack -/
@[expose] public section
noncomputable section
open PMix.Tower PMix.Sampling Finset
open scoped Classical
namespace PMix.Columns.Partitions

variable {A : Type*} (P : Partitions A) {p s q : ℕ}

theorem row_factor [Nonempty A] (hs : p ≤ s) (hq : s ≤ q) (x : ℝ) (J : A) :
    P.rows p x q J =
      ((P.tile hq J).stack (P.pos q J)).push x (P.rows p x s) := by
  funext I
  rw [rows,P.raw_factor hs hq,sum_mul,Finset.sum_div,Stack.push,Finset.sum_apply]
  refine sum_congr rfl fun u _ ↦ ?_
  let W := P.tile hq J
  have h₁ : (P.h s (W.label u):ℂ) ≠ 0 := by exact_mod_cast (P.pos _ _).ne'
  have h₂ : (P.h q J:ℂ) ≠ 0 := by exact_mod_cast (P.pos _ _).ne'
  simp only [Stack.term,Tiling.stack,Pi.smul_apply,smul_eq_mul,rows,Complex.ofReal_div,
    Complex.ofReal_natCast]
  unfold W at h₁
  field_simp

theorem capped {S K : ℝ} (hu : ∀ J, (P.h q J : ℝ) ≤ S)
    (hb : ∀ J I, (P.h p I:ℝ) / P.h q J ≤ K / S) :
    Capped (fun t ↦ P.rows p t q) S K := by
  intro J I
  have hh : (P.occ p q J I).card ≤ P.h q J := by
    unfold occ
    exact (card_filter_le _ _).trans_eq (card_range _)
  refine ⟨P.occ p q J I,(Nat.cast_le.mpr hh).trans (hu J),
    fun v hv ↦ (Nat.cast_le.mpr (P.mem_occ hv).le).trans (hu J),?_⟩
  intro x
  have he : poly (P.occ p q J I) (fun _ ↦ 1) x = P.raw p q x J I := by simp [poly,raw]
  change ‖P.rows p x q J I‖ ≤ _
  rw [he,rows,norm_div,norm_mul,Complex.norm_natCast,Complex.norm_natCast,
    mul_comm ‖P.raw p q x J I‖,mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (hb J I) (norm_nonneg _)

end PMix.Columns.Partitions
