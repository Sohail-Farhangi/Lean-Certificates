module

public import PCoeff.GroupingMinors

/-! # Uniform control of the correction to the next full block -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Grouping
open PMix.Wedge Matrix
open scoped Matrix
variable {k d : ℕ} {ι η : Type} {A : ι → Square k} {D : η → Square k} {δ : ℝ} {M N : Square k}


theorem pad_le [NeZero k] (hm : Admissible δ M) (hn : Admissible δ N)
    {C : ℝ} (h : second (M*N) ≤ C) : second M ≤ cost N * C := by
  have hh := (div_le_iff₀ (hm.mul hn).size_pos).mp h
  have hc := (hm.mul hn).nonneg.second_ge.trans h
  apply (div_le_iff₀ hm.size_pos).mpr
  apply (minors_lower hn.unit M).trans
  apply le_trans (mul_le_mul_of_nonneg_left
    (hh.trans (mul_le_mul_of_nonneg_left (size_mul_upper hm.nonneg hn.nonneg) hc))
      (norm_nonneg _))
  unfold cost
  exact le_of_eq (by ring)

theorem carry_high [NeZero k] (ha : ∀ i, Admissible δ (A i))
    (h : ∀ C : ℝ, ∃ l, C < second (multiply A l)) (hd : 0 < d) (i : ι)
    (hc : ∀ w : Chunk ι d, ∃ j, D j = chunk A d w) (C : ℝ) :
    ∃ w, C < second (multiply D w) := by
  by_contra! hh
  obtain ⟨r,_,hr⟩ := Finset.exists_max_image Finset.univ
    (fun b : Fin (d+1) ↦ cost (A i ^ b.val) * C) Finset.univ_nonempty
  obtain ⟨l,hl⟩ := h (cost (A i ^ r.val) * C)
  obtain ⟨b,w,hw⟩ := block_pad A hd i l
  classical
  obtain ⟨v,hv⟩ := Carries.word (A:=chunk A d) (F:=w.toFinset)
    (fun a _ ↦ hc a) (l:=w) (fun _ h ↦ List.mem_toFinset.mpr h)
  have hg := hh v
  rw [hv,hw] at hg
  have ht : Admissible δ (A i ^ b.val) := by
    simpa [multiply] using Admissible.words ha (List.replicate b.val i)
  exact hl.not_ge ((pad_le (Admissible.words ha l) ht hg).trans (hr b (Finset.mem_univ _)))

end Grouping

end PMix.Fixed
