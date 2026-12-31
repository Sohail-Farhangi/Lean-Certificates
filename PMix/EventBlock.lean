module

public import PMix.Rounding
public import PMix.SparseBlocks

/-! # From a logarithmic exceptional set to a sparse correction block (§3)
Indices of correction events here are one-based, as in the paper. -/

@[expose] public section
noncomputable section
open Filter Finset
namespace PMix.Rounding

variable {d : ℕ} {D : Matrix (Fin d) (Fin d) ℤ} {l : ℝ}

def events (D : Matrix (Fin d) (Fin d) ℤ) (l u : ℝ) (n : ℕ) : Finset ℕ :=
  (active D l u n).image Nat.succ

theorem event_iff {u : ℝ} {n j : ℕ} (hj : j+d < n) :
    j+1 ∈ events D l u n ↔ correction D l u j ≠ 0 := by
  simp only [events, active, mem_image, mem_filter, mem_range, Nat.succ_inj]
  exact ⟨fun ⟨i,⟨_,h⟩,hi⟩ ↦ hi ▸ h,fun h ↦ ⟨j,⟨by omega,h⟩,rfl⟩⟩

/-- A failure at logarithmic scale along arbitrarily large lengths may choose
a fresh frequency each time. The constants B and c are nevertheless uniform. -/
theorem sparse_events (hd : 0 < d) (he : Eigen D l) (hl : 1 < l)
    {a b η A : ℝ} (ha : 0 < a) (hη : η ≤ threshold D) (hA : 0 ≤ A)
    {Q : ℕ} (hQ : 3 < Q)
    (hs : ∀ N : ℕ, ∃ n ≥ N, ∃ x : ℝ, (a ≤ |x| ∧ |x| ≤ b) ∧
      ((badIndices l x η n).card : ℝ) ≤ A * Real.log n) :
    ∃ B : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ M : ℕ, ∃ (x : ℝ) (m u v : ℕ),
      (a ≤ |x| ∧ |x| ≤ b) ∧ M ≤ m ∧ m ≤ u ∧ u ≤ v ∧ v ≤ 2*m ∧
      c * m ≤ (v : ℝ) - u ∧ nearest d l x u ≠ 0 ∧
      (∀ j, u ≤ j → j < v → correction D l x j = 0) ∧
      ((Ico v (Q*m)).filter fun j ↦ correction D l x j ≠ 0).card ≤ B := by
  have h : ∀ N : ℕ, ∃ n ≥ N, ∃ x : ℝ, (a ≤ |x| ∧ |x| ≤ b) ∧
      ((events D l x n).card : ℝ) ≤ (((d+1 : ℕ) : ℝ) * A) * Real.log n := by
    intro N
    obtain ⟨n,hn,x,hx,hcard⟩ := hs N
    refine ⟨n,hn,x,hx,?_⟩
    have hi : (events D l x n).card ≤ (d+1) * (badIndices l x η n).card :=
      card_image_le.trans (active_card_le_of_le he hη x n)
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hcard (Nat.cast_nonneg _))
    exact_mod_cast hi
  obtain ⟨B,c,hc,hb⟩ := sparse_blocks (P := fun _ x ↦ a ≤ |x| ∧ |x| ≤ b)
    (fun n x ↦ events D l x n) (mul_nonneg (Nat.cast_nonneg _) hA) hQ d h
  obtain ⟨N,hN⟩ := uniform_nearest_ne_zero hd hl ha
  refine ⟨B,c,hc,fun M ↦ ?_⟩
  obtain ⟨n,x,m,u,v,hx,_,hm,_,hend,_,hfew,hu,huv,hv,hgap,hzero⟩ := hb (max M N)
  have hq : 2*m ≤ Q*m := Nat.mul_le_mul_right _ (by omega)
  refine ⟨x,m,u,v,hx,by omega,hu,huv,hv,hgap,hN _ (by omega) _ hx.1,?_,?_⟩
  · intro j hju hjv
    by_contra hne
    exact hzero (j+1) (by omega) (by omega) ((event_iff (by omega)).mpr hne)
  · refine le_trans ?_ hfew
    apply card_le_card_of_injOn Nat.succ
    · intro j hj
      obtain ⟨hmem,hne⟩ := mem_filter.mp hj
      rw [mem_Ico] at hmem
      exact mem_corrections.mpr ⟨(event_iff (by omega)).mpr hne, by omega, by omega⟩
    · exact Nat.succ_injective.injOn

end PMix.Rounding
