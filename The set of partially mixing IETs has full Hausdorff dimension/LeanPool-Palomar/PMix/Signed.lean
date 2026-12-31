module

public import PMix.RowHit

/-! # A strict sign certificate survives arbitrary prefixes -/
@[expose] public section
noncomputable section
open Matrix Finset Filter Topology
open scoped Matrix
namespace PMix.Wedge

variable {k : ℕ} {δ : ℝ} {M : Square k} {x v : Row k}

/-- All entries have a common, strict sign. -/
def Signed (v : Row k) : Prop := ∃ t : ℝ, ∀ i, 0 < t * v i

theorem positive_pair {t : ℝ} (ht' : ∀ i, 0 < t * v i) (hx : ∀ i, 0 ≤ x i) (ht : 0 < total x) :
    0 < t * (x ⬝ᵥ v) := by
  obtain ⟨j,hj⟩ : ∃ j, 0 < x j := by
    by_contra! hn
    exact ht.not_ge (sum_nonpos fun i _ ↦ hn i)
  simp only [dotProduct,mul_sum,mul_left_comm t]
  exact sum_pos' (fun i _ ↦ mul_nonneg (hx i) (ht' i).le)
    ⟨j,mem_univ _,mul_pos hj (ht' j)⟩

theorem Signed.pair (h : Signed v) (hx : ∀ i, 0 ≤ x i) (ht : 0 < total x) :
    x ⬝ᵥ v ≠ 0 := by
  obtain ⟨t,ht'⟩ := h
  exact right_ne_zero_of_mul (positive_pair ht' hx ht).ne'

theorem Signed.mul (h : Signed v) (hm : Admissible δ M) : Signed (M *ᵥ v) := by
  obtain ⟨t,ht⟩ := h
  exact ⟨t,fun i ↦ positive_pair ht (hm.nonneg i) (zero_lt_one.trans_le (hm.grows i))⟩

theorem Signed.unscale {t : ℝ} (h : Signed (t • v)) : Signed v := by
  obtain ⟨s,hs⟩ := h
  exact ⟨s*t,fun i ↦ by rw [mul_assoc]; exact hs i⟩

theorem Signed.eventual {α : Type*} {p : Filter α} {y : α → Row k}
    (h : Signed v) (ht : Tendsto y p (𝓝 v)) :
    ∀ᶠ a in p, Signed (y a) := by
  obtain ⟨t,hs⟩ := h
  have he : ∀ᶠ a in p, ∀ i, 0 < t * y a i := eventually_all.mpr fun i ↦
    (((continuous_apply i).continuousAt.tendsto.comp ht).const_mul t).eventually
      (lt_mem_nhds (hs i))
  exact he.mono fun a ha ↦ ⟨t,ha⟩

end PMix.Wedge
