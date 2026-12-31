module

public import PCoeff.GateTune
public import PCoeff.GateFoothold

/-! # Only the omitted initial sites can be lost when moving the window -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Window.Gate

open PMix.Tree PMix.Wedge Matrix Finset Real
open scoped Matrix Classical
variable {k : ℕ} {ι : Type*} {A : ι → Square k} {x y z v : Row k} {M : Square k}
  {B δ a t c : ℝ} {m n j d : ℕ}

variable {σ ζ η : ℝ} {L b e l : ℕ} (q : Tune k B δ σ c η ζ L)
  {h : Row k} {ω : ℕ → ι} {H : ℕ → Row k}


theorem hits_move (H : ℕ → Row k) (η t : ℝ) {u b n l d : ℕ}
    (hl : b ≤ u + d) (hr : u+l ≤ b+n) :
    (hits H η t u l).card ≤ (hits H η t b n).card + d := by
  let S := hits H η t u l
  have he : (S \ Finset.range d).card ≤ (hits H η t b n).card := by
    apply card_le_card_of_injOn (fun i ↦ u+i-b)
    · intro i hi
      obtain ⟨hi,hj⟩ := mem_sdiff.mp hi
      obtain ⟨hi,ht⟩ := mem_filter.mp hi
      rw [Finset.mem_range] at hi hj
      apply mem_filter.mpr
      refine ⟨Finset.mem_range.mpr (by dsimp; omega),?_⟩
      rw [show b + (u+i-b) = u+i by omega]
      exact ht
    · intro i hi j hj eq
      have hi' := (mem_sdiff.mp hi).2
      have hj' := (mem_sdiff.mp hj).2
      rw [Finset.mem_range] at hi' hj'
      dsimp at eq
      omega
  have hb : (S ∩ Finset.range d).card ≤ d :=
    (Finset.card_le_card Finset.inter_subset_right).trans_eq (card_range d)
  exact (card_sdiff_add_card_inter S (Finset.range d)).symm.le.trans (Nat.add_le_add he hb)


include q in
theorem Tune.retain (hl : e+l ≤ b+n) (he : ((b-e:ℕ):ℝ) ≤ ζ*m)
    (ht : c*m < ((hits H η t e l).card:ℝ)) :
    c/2*m < ((hits H η t b n).card:ℝ) := by
  have hh := Nat.cast_le (α:=ℝ) |>.mpr
    (hits_move H η t (d:=b-e) (by omega) hl)
  rw [Nat.cast_add] at hh
  linarith only [ht,hh,he,mul_le_mul_of_nonneg_right q.half (Nat.cast_nonneg m)]

end PMix.Window.Gate
