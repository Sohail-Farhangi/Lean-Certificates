module

public import PMix.WideRows

/-! # The polynomial bound is uniform in the initial stage -/
@[expose] public section
noncomputable section
open PMix.Tower PMix.Sampling Finset
open scoped Classical
namespace PMix.Columns.Partitions

variable {A : Type*} (P : Partitions A) {p q s u v a : ℕ} {I J M : A}

theorem wide_cap {S δ : ℝ} (hp : p ≤ q) {l : ℕ} (hl : ∀ I, l ≤ P.h p I)
    (hs : 0 < S) (hd : 0 < δ) (hm : ∀ J, δ*S ≤ P.h q J) (hu : ∀ J, (P.h q J:ℝ) ≤ S) :
    Capped (fun t ↦ P.wide p l t q) S δ⁻¹ := by
  intro J I
  have hb := fun v hv ↦ P.block_lt (J:=J) (u:=v) hp (hl I) hv
  have hsub : P.block p q l J I ⊆ range (P.h q J) := fun v hv ↦ mem_range.mpr (hb v hv)
  refine ⟨P.block p q l J I,(Nat.cast_le.mpr ((card_le_card hsub).trans_eq
    (card_range _))).trans (hu J),fun v hv ↦ (Nat.cast_le.mpr (hb v hv).le).trans (hu J),?_⟩
  intro t
  have he : poly (P.block p q l J I) (fun _ ↦ 1) t =
      (P.h q J:ℂ) * P.wide p l t q J I := by
    simpa only [poly,one_mul] using P.wide_entry hp (hl I) t J
  rw [he,norm_mul,Complex.norm_natCast,div_eq_mul_inv,← mul_inv,le_inv_mul_iff₀ (mul_pos hd hs)]
  exact mul_le_mul_of_nonneg_right (hm J) (norm_nonneg _)

end PMix.Columns.Partitions
