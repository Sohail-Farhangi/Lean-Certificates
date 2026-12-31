module

public import PMix.Favorable
public import PMix.Atlas

/-! # Full dimension with a prescribed favorable chart -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Tree PMix.SectionMap MeasureTheory
open scoped Matrix ENNReal
namespace PMix.Reversal

variable {n : ℕ}

def favorableParameters (n : ℕ) : Set (Row (n+2)) :=
  {x | ∃ U : Atlas n, Favorable U.M ∧ x ∈ U.family.regularSet}

theorem favorable_subset : favorableParameters n ⊆ regularParameters n := by
  rintro x ⟨U,_,hx⟩
  exact ⟨U,hx⟩

theorem favorable_loss (hn : 2 ≤ n) (he : Even n) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Atlas n, Favorable U.M ∧ U.family.loss < ε ∧
      ∃ δ, Qualified U.family.L.dictionary U.family.A U.family.initialHeight δ := by
  classical
  obtain ⟨M,hM⟩ := favorable (show 0 < n+1 by omega) (he.add (by decide : Even 2))
  let S := M.sectionMap
  let a := -Real.log (1-S.c)
  let C := Real.log (2 * S.δ⁻¹ ^ (n+2))
  have ha : 0 < a := S.G.rate
  obtain ⟨N,hN⟩ := exists_nat_gt ((1+C)/(ε*a))
  let d := N+1
  have hd : 0 < d := Nat.succ_pos N
  obtain ⟨F,hF⟩ := M.qualified hn he _ hd
  let p : S.Words d := ⟨List.replicate d M.baseLetter,List.length_replicate⟩
  let G := insert p F
  have hp : p ∈ G := Finset.mem_insert_self _ _
  have : Countable S.I := S.count
  obtain ⟨L⟩ := S.H.exists_block_selection S.hu S.cover hd G
  let U : Atlas n := ⟨M,d,hd,G,L,p,hp⟩
  refine ⟨U,hM,?_,hF G (Finset.subset_insert _ _) L p hp⟩
  apply (div_lt_iff₀ U.family.ha).mpr
  change 1+C < ε * (a * (d:ℝ))
  have ht := (div_lt_iff₀ (mul_pos hε ha)).mp hN
  have hl : (N:ℝ) ≤ d := by exact_mod_cast Nat.le_succ N
  linarith only [ht,mul_le_mul_of_nonneg_left hl (mul_pos hε ha).le]


theorem full_favorable (hn : 2 ≤ n) (he : Even n) :
    dimH (favorableParameters n) = ((n+1 : ℕ) : ℝ≥0∞) := by
  apply le_antisymm
  · have hi : favorableParameters n ⊆ {x : Row (n+2) | ∑ i, x i = 1} :=
      fun _ hx ↦ (regular_normalized (favorable_subset hx)).2
    exact (dimH_mono hi).trans (dimH_sum_one_le _ (by omega))
  let u := dimH (favorableParameters n)
  by_contra! hlt
  change u < _ at hlt
  have hut : u ≠ ⊤ := (hlt.trans_le le_top).ne
  have hreal := ENNReal.toReal_strict_mono (by finiteness) hlt
  rw [ENNReal.toReal_natCast,Nat.cast_add,Nat.cast_one] at hreal
  obtain ⟨U,hU,hl,δ,hq⟩ := favorable_loss hn he (sub_pos.mpr hreal)
  have ht : ENNReal.ofReal (n+1-U.family.loss) ≤ u :=
    (U.family.regular_dim hq).trans (dimH_mono (fun _ hx ↦ ⟨U,hU,hx⟩))
  have hr := ENNReal.toReal_mono hut ht
  rw [ENNReal.toReal_ofReal (by linarith [ENNReal.toReal_nonneg (a := u)])] at hr
  linarith

end PMix.Reversal
