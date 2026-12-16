module
public import Katznelson.GateChain
public import Katznelson.ReadData

/-! Three geometric budgets replace division by the number of active channels. The total error in each comparison is at most 1/4. -/
@[expose] public section
noncomputable section
namespace Katznelson.Palette
open Spin FiniteRotation
open scoped Real Quaternion

def share (x : ℝ) (i : ℕ) : ℝ := x / 2^(i+1)

theorem parts (x : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, share x k = x - x / 2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,share,pow_succ]
    ring

theorem cap {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : ∑ k ∈ Finset.range n, share x k ≤ x := by
  rw [parts]
  exact sub_le_self _ (by positivity)

def cost (i j k : ℕ) : ℝ := share (share (share (1/4) i) j) k

theorem charged (i j k : ℕ) : 0 < cost i j k := by unfold cost share; positivity

def tolerance (i j k : ℕ) := (allowance k _ (charged i j k)).choose

theorem approved (i j k : ℕ) : Budget k (cost i j k) (tolerance i j k) :=
  (allowance k _ (charged i j k)).choose_spec.2

theorem precision (B : ℕ → ℕ) (n : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/4 ∧ ∀ i ≤ n, ∀ j < B i, δ < tolerance i j (n-i) := by
  let L := (Finset.range (n+1)).sigma (fun i => Finset.range (B i))
  let S := insert (1/4:ℝ) (L.image fun x => tolerance x.1 x.2 (n-x.1))
  have hn : S.Nonempty := Finset.insert_nonempty _ _
  have hp : 0 < S.min' hn := by
    have hm := S.min'_mem hn
    rcases Finset.mem_insert.mp hm with h | h
    · rw [h]; norm_num
    obtain ⟨x,_,hx⟩ := Finset.mem_image.mp h
    rw [← hx]
    exact (allowance _ _ (charged _ _ _)).choose_spec.1
  have hf : ∀ a ∈ S, S.min' hn / 2 < a := fun a ha =>
    (half_lt_self hp).trans_le (Finset.min'_le S a ha)
  refine ⟨_,half_pos hp,hf _ (Finset.mem_insert_self ..),fun i hi j hj => hf _ ?_⟩
  apply Finset.mem_insert_of_mem
  exact Finset.mem_image.mpr ⟨⟨i,j⟩,Finset.mem_sigma.mpr
    ⟨Finset.mem_range.mpr (by simpa using hi),Finset.mem_range.mpr hj⟩,rfl⟩

end Katznelson.Palette
end
