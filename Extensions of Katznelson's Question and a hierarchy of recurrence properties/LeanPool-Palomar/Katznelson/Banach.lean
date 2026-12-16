module
public import Katznelson.Folner

/-! Identification of the interval test with the limsup of the suprema of translated densities. -/
@[expose] public section
noncomputable section
namespace Katznelson.Paper
open Set MeasureTheory TopologicalSpace Filter Topology


open Classical in
/-- Count terms in a+1,...,a+N by the offset 0 ≤ i < N. -/
def proportion (A : Set ℤ) (N : ℕ) (a : ℤ) : ℝ :=
  (((Finset.range N).filter (fun i : ℕ => a+1+i ∈ A)).card : ℝ) / N

def maximal (A : Set ℤ) (N : ℕ) : ℝ := ⨆ a : ℤ, proportion A N a

def upperBanach (A : Set ℤ) : ℝ := limsup (maximal A) atTop

variable (A : Set ℤ)

theorem proportion_le (N : ℕ) (a : ℤ) : proportion A N a ≤ 1 := by
  classical
  by_cases hn : N = 0
  · simp [proportion,hn]
  rw [proportion,div_le_iff₀ (by positivity),one_mul]
  exact Nat.cast_le.mpr ((Finset.card_le_card (Finset.filter_subset _ _)).trans
    (Finset.card_range N).le)

theorem le_maximal (N : ℕ) (a : ℤ) : proportion A N a ≤ maximal A N :=
  le_ciSup (show BddAbove (range (proportion A N)) from
    ⟨1,by rintro _ ⟨b,rfl⟩; exact proportion_le A N b⟩) a

theorem maximal_nonneg (N : ℕ) : 0 ≤ maximal A N :=
  le_trans (show 0 ≤ proportion A N 0 by unfold proportion; positivity) (le_maximal A N 0)

theorem bounded : IsBoundedUnder (· ≤ ·) atTop (maximal A) :=
  isBoundedUnder_of_eventually_le (a := 1)
    (Eventually.of_forall fun N => ciSup_le (proportion_le A N))

theorem cobounded : IsCoboundedUnder (· ≤ ·) atTop (maximal A) :=
  (isBoundedUnder_of_eventually_ge (Eventually.of_forall (maximal_nonneg A))).isCoboundedUnder_le

theorem upper_nonneg : 0 ≤ upperBanach A :=
  le_limsup_of_frequently_le (Eventually.of_forall (maximal_nonneg A)).frequently (bounded A)

theorem shift_count (m : ℕ) (a : ℤ) :
    proportion A (m+1) a = ((offsets A (a+1) m).card : ℝ) / ((m:ℝ)+1) := by
  unfold proportion offsets
  rw [Nat.cast_add,Nat.cast_one]

theorem positive_iff : 0 < upperBanach A ↔ Positive A := by
  constructor
  · intro h
    obtain ⟨δ,hδ,hlt⟩ := exists_between h
    refine ⟨δ,hδ,fun N => ?_⟩
    obtain ⟨n,hn,hn'⟩ := frequently_atTop.mp
      (frequently_lt_of_lt_limsup (cobounded A) hlt) (N+1)
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := n) (by omega)
    obtain ⟨a,ha⟩ := exists_lt_of_lt_ciSup (show δ < ⨆ a, proportion A (m+1) a from hn')
    rw [shift_count,lt_div_iff₀ (by positivity)] at ha
    exact ⟨m,by omega,a+1,ha.le⟩
  · rintro ⟨δ,hδ,h⟩
    refine lt_of_lt_of_le hδ (le_limsup_of_frequently_le (frequently_atTop.mpr ?_) (bounded A))
    intro N
    obtain ⟨m,hm,a,ha⟩ := h N
    refine ⟨m+1,by omega,le_trans ?_ (le_maximal A _ (a-1))⟩
    rw [shift_count,sub_add_cancel,le_div_iff₀ (by positivity)]
    exact ha

theorem zero_iff : upperBanach A = 0 ↔ ¬ Positive A := by
  rw [← positive_iff,not_lt]
  exact ⟨fun h => h.le,fun h => le_antisymm h (upper_nonneg A)⟩

/-- Proposition 3.1 in terms of the displayed limsup. -/
theorem folner_density (h : 0 < upperBanach A) :
    ∃ B : Box, upperBanach (B.region \ Diff A) = 0 := by
  obtain ⟨B,hb⟩ := folner ((positive_iff A).mp h)
  exact ⟨B,(zero_iff _).mpr hb⟩

end Katznelson.Paper
end
