module

public import PMix.TowerLoss

/-! # A first crossing for suffix densities of an arbitrary predicate -/
@[expose] public section
noncomputable section
open Finset PMix.Tower
open scoped Classical

namespace PMix.Cascade

def weight (F : ℕ → Prop) (s m : ℕ) : ℝ := violations F s m

theorem weight_dom {F G J : ℕ → Prop} {s m : ℕ}
    (h : ∀ i, F i → G i ∨ J i) :
    weight F s m ≤ weight G s m + weight J s m := by
  have hp : (Ico s m).filter F ⊆ (Ico s m).filter G ∪ (Ico s m).filter J := by
    intro i hi
    obtain ⟨hi,hf⟩ := mem_filter.mp hi
    simpa [hi] using h i hf
  unfold weight violations
  exact_mod_cast (card_le_card hp).trans (card_union_le _ _)

theorem weight_split (F : ℕ → Prop) (s j m : ℕ) :
    weight F s m ≤ weight F s j + weight F j m := by
  have hp : (Ico s m).filter F ⊆ (Ico s j).filter F ∪ (Ico j m).filter F := by
    intro i hi
    simp only [mem_union,mem_filter,mem_Ico] at hi ⊢
    rcases lt_or_ge i j with h|h
    · exact .inl ⟨⟨hi.1.1,h⟩,hi.2⟩
    exact .inr ⟨⟨h,hi.1.2⟩,hi.2⟩
  unfold weight violations
  exact_mod_cast (card_le_card hp).trans (card_union_le _ _)

theorem weight_shrink (F : ℕ → Prop) {s j m : ℕ} (h : s ≤ j) :
    weight F j m ≤ weight F s m := by
  unfold weight violations
  exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (Ico_subset_Ico h le_rfl)))

theorem weight_skip (F : ℕ → Prop) (s m k : ℕ) :
    weight F s m ≤ k + weight F (s+k) m := by
  unfold weight
  exact_mod_cast violations_skip F s m k

/-- Choose the shortest suffix of length at least L with density ≥ ρ.
The last L places must have density below ρ/2, not just below ρ:
the half-suffix might be shorter than L. -/
theorem crossing (F : ℕ → Prop) {p N L : ℕ} {ρ : ℝ} (hr : 0 < ρ)
    (hL : 1 ≤ ρ * L) (hle : L ≤ N-p)
    (hlow : weight F (N-L) N < ρ * L / 2)
    (hhigh : ρ * ↑(N-p) ≤ weight F p N) :
    ∃ m : ℕ, L < m ∧ p+m ≤ N ∧ weight F (N-m) N ≤ 2*ρ*m ∧
      ρ*m/2 ≤ weight F (N-m) (N-m/2) := by
  have hL0 : 0 < L := Nat.pos_of_ne_zero fun e ↦ by norm_num [e] at hL
  let good := fun m : ℕ ↦ L ≤ m ∧ ρ*m ≤ weight F (N-m) N
  have ex : ∃ m, good m := ⟨N-p,hle,by rwa [show N-(N-p) = p by omega]⟩
  let m := Nat.find ex
  obtain ⟨hLm,hfull⟩ := show good m from Nat.find_spec ex
  have hmn : m ≤ N-p := Nat.find_min' ex (show good (N-p) from
    ⟨hle,by rwa [show N-(N-p) = p by omega]⟩)
  have hlt : L < m := hLm.lt_of_ne fun e ↦ by rw [e] at hlow hL; linarith
  have hprev : ∀ i : ℕ, L ≤ i → i < m → weight F (N-i) N < ρ*i :=
    fun i hi him ↦ lt_of_not_ge fun hh ↦ Nat.find_min ex him ⟨hi,hh⟩
  have hρm : ρ * L ≤ ρ * m := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hLm) hr.le
  refine ⟨m,hlt,by omega,?_,?_⟩
  · have hi := hprev (m-1) (by omega) (by omega)
    have hstep := weight_skip F (N-m) N 1
    rw [show N-m+1 = N-(m-1) by omega,Nat.cast_one] at hstep
    have hmono : ρ * ↑(m-1) ≤ ρ*m :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le _ _)) hr.le
    linarith
  have htail : weight F (N-m/2) N ≤ ρ*m/2 := by
    by_cases h : L ≤ m/2
    · have hi := hprev (m/2) h (by omega)
      have hc : 2 * ((m/2:ℕ):ℝ) ≤ m := by
        exact_mod_cast (show 2*(m/2) ≤ m by omega)
      linarith only [hi,mul_le_mul_of_nonneg_left hc hr.le]
    have hs := weight_shrink (m:=N) F (show N-L ≤ N-m/2 by omega)
    linarith
  linarith only [hfull,htail,weight_split F (N-m) (N-m/2) N]

end PMix.Cascade
