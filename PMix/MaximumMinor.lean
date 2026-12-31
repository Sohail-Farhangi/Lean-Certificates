module

public import PMix.Minors
public import PMix.ColumnPair

/-! # A normalized test for a maximum minor -/
@[expose] public section
noncomputable section
open Matrix Finset
open scoped Matrix
namespace PMix.Wedge

variable {k : ℕ} {M : Square k}

theorem minor_max [NeZero k] (M : Square k) :
    ∃ i j a b, |cross (M.col a) (M.col b) i j| = ‖minors M‖ := by
  obtain ⟨⟨i,j,a,b⟩,_,h⟩ := Finset.exists_max_image univ
    (fun z : Fin k × Fin k × Fin k × Fin k ↦
      |cross (M.row z.1) (M.row z.2.1) z.2.2.1 z.2.2.2|) univ_nonempty
  refine ⟨i,j,a,b,?_⟩
  rw [← minor_flip]
  apply le_antisymm (minor_le _ _ _ _ _)
  apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
  intro r
  apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
  intro s
  exact bound_blade (abs_nonneg _) fun p q ↦ h (r,s,p,q) (mem_univ _)

theorem test_columns (M : Square k) (a b : Fin k) (x y : Row k) :
    test (M.col a) (M.col b) (cross x y) = cross (x ᵥ* M) (y ᵥ* M) a b := by
  rw [test_cross,cross]
  change (x ᵥ* M) a * (y ᵥ* M) b - (y ᵥ* M) a * (x ᵥ* M) b = _
  ring

theorem normalized_minor [NeZero k] (hm : 0 < ‖minors M‖) :
    ∃ z ∈ pairs k, ∀ x y : Row k,
      ‖minors M‖ * |test z.1 z.2 (cross x y)| ≤ ‖cross (x ᵥ* M) (y ᵥ* M)‖ := by
  obtain ⟨i,j,a,b,he⟩ := minor_max M
  have hn := abs_pos.mp (hm.trans_eq he.symm)
  have hh (r t : Fin k) : |cross (M.col a) (M.col b) r t| ≤
      |cross (M.col a) (M.col b) i j| := by
    rw [he,← minor_flip]
    exact minor_le _ _ _ _ _
  obtain ⟨z,hz,h⟩ := pair_normal hn hh
  refine ⟨z,hz,?_⟩
  intro x y
  rw [← he,← h,test_columns]
  exact abs_blade _ _ _

end PMix.Wedge
