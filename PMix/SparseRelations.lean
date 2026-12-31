module

public import PMix.Conjugates
public import PMix.SuperLog

/-! # Reduction of the scalar count to sparse algebraic relations (§3)
The coefficients of the powers lie in one finite alphabet, without passing
to a subsequence. The first index is separated from all the powers by a
positive fraction of the block length.
-/
@[expose] public section
noncomputable section
open Finset
namespace PMix.Rounding

variable {d : ℕ} {D : Matrix (Fin d) (Fin d) ℤ} {l : ℝ}

def UniformCount (D : Matrix (Fin d) (Fin d) ℤ) (l a b : ℝ) : Prop :=
  Schedule.SuperLog (fun (u : {x : ℝ // a ≤ |x| ∧ |x| ≤ b}) n ↦
    (badIndices l u.1 (threshold D) n).card)

variable {K : Type*} [Field K] {v : Fin d → K} {β : K}

theorem trace_sparse (h : RightEigen D v β) (hb : β ≠ 0) (l x : ℝ)
    {u w t : ℕ} (hu : u ≤ w) (hw : w ≤ t)
    (hgap : ∀ j, u ≤ j → j < w → correction D l x j = 0) :
    traceVal v β l x t = traceVal v β l x u +
      ∑ j ∈ (Ico w t).filter (fun j ↦ correction D l x j ≠ 0),
        β⁻¹ ^ (j+1) * evalRow v (correction D l x j) := by
  have hz : (Ico u w).filter (fun j ↦ correction D l x j ≠ 0) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro j hj
    obtain ⟨hh,hn⟩ := mem_filter.mp hj
    exact hn (hgap j (mem_Ico.mp hh).1 (mem_Ico.mp hh).2)
  rw [trace_block h hb l x hw, trace_block h hb l x hu, hz, sum_empty, add_zero]

/-- The precise sparse relations whose exclusion is sufficient for the
superlogarithmic estimate at the positive threshold from Rounding.lean. -/
def SparseRelations (D : Matrix (Fin d) (Fin d) ℤ) (v : Fin d → K) (β : K)
    (l a b : ℝ) (Q : ℕ) : Prop :=
  ∃ B : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ M : ℕ, ∃ (x : ℝ) (m u : ℕ)
      (J : Finset ℕ) (z : ℕ → Fin d → ℤ),
    (a ≤ |x| ∧ |x| ≤ b) ∧ M ≤ m ∧ m ≤ u ∧ u ≤ 2*m ∧
    nearest d l x u ≠ 0 ∧ J.card ≤ B ∧
    (∀ j ∈ J, j+1 ≤ Q*m ∧ (u : ℝ) + c*m ≤ j ∧ z j ∈ alphabet D ∧ z j ≠ 0) ∧
    traceVal v β l x (Q*m) = traceVal v β l x u +
      ∑ j ∈ J, β⁻¹ ^ (j+1) * evalRow v (z j)

theorem uniformCount_of_no_sparse (hd : 0 < d) (he : Eigen D l) (hl : 1 < l)
    (hv : RightEigen D v β) (hb : β ≠ 0)
    {a b : ℝ} (ha : 0 < a) {Q : ℕ} (hQ : 3 < Q)
    (h : ¬ SparseRelations D v β l a b Q) : UniformCount D l a b := by
  intro A hA
  by_contra hbad
  push Not at hbad
  have hs : ∀ N : ℕ, ∃ n ≥ N, ∃ x : ℝ, (a ≤ |x| ∧ |x| ≤ b) ∧
      ((badIndices l x (threshold D) n).card : ℝ) ≤ A * Real.log n := by
    intro N
    obtain ⟨n,hn,x,hx⟩ := hbad N
    exact ⟨n,hn,x.val,x.property,hx.le⟩
  obtain ⟨B,c,hc,hblocks⟩ := sparse_events hd he hl ha le_rfl hA.le hQ hs
  apply h
  refine ⟨B,c,hc,fun M ↦ ?_⟩
  obtain ⟨x,m,u,w,hx,hm,hu,huw,hw,hg,hne,hgap,hfew⟩ := hblocks M
  have hwt := hw.trans (Nat.mul_le_mul_right m (show 2 ≤ Q by omega))
  refine ⟨x,m,u,_,correction D l x,hx,hm,hu,huw.trans hw,hne,hfew,?_,
    trace_sparse hv hb l x huw hwt hgap⟩
  intro j hj
  obtain ⟨hmem,hcorr⟩ := mem_filter.mp hj
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hmem
  exact ⟨h₂, by linarith [Nat.cast_le (α := ℝ) |>.mpr h₁], correction_mem he x j, hcorr⟩

end PMix.Rounding
