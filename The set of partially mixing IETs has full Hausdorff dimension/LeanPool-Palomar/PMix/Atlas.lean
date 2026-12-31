module

public import PMix.RegularDimension

/-! # Arbitrarily small loss using marked dictionaries, without a prescribed schedule -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Tree PMix.SectionMap MeasureTheory
open scoped Matrix ENNReal
namespace PMix.Reversal

structure Atlas (n : ℕ) where
  M : Marking (n+1)
  d : ℕ
  hd : 0 < d
  G : Finset (M.sectionMap.Words d)
  L : (M.sectionMap.S.blocks d hd).Selection (coneNormal M.sectionMap.S.base) G
  p : M.sectionMap.Words d
  hp : p ∈ G

variable {n : ℕ}

def Atlas.family (U : Atlas n) := U.M.sectionMap.select U.L U.p U.hp

def regularParameters (n : ℕ) : Set (Row (n+2)) :=
  {x | ∃ U : Atlas n, x ∈ U.family.regularSet}

theorem small_loss (hn : 2 ≤ n) (he : Even n) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Atlas n, U.family.loss < ε ∧
      ∃ δ, Qualified U.family.L.dictionary U.family.A U.family.initialHeight δ := by
  classical
  obtain ⟨M⟩ := marking_exists (show 0 < n+1 by omega)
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
  refine ⟨U,?_,hF G (Finset.subset_insert _ _) L p hp⟩
  apply (div_lt_iff₀ U.family.ha).mpr
  change 1+C < ε * (a * (d:ℝ))
  have ht := (div_lt_iff₀ (mul_pos hε ha)).mp hN
  have hl : (N:ℝ) ≤ d := by exact_mod_cast Nat.le_succ N
  linarith only [ht,mul_le_mul_of_nonneg_left hl (mul_pos hε ha).le]


theorem regular_normalized {x : Row (n+2)} (hx : x ∈ regularParameters n) :
    Normalized x := by
  obtain ⟨U,_,_,ω,_,rfl⟩ := hx
  exact U.family.normalized ω

theorem full_regular (hn : 2 ≤ n) (he : Even n) :
    dimH (regularParameters n) = ((n+1 : ℕ) : ℝ≥0∞) := by
  apply le_antisymm
  · have hi : regularParameters n ⊆ {x : Row (n+2) | ∑ i, x i = 1} :=
      fun _ hx ↦ (regular_normalized hx).2
    exact (dimH_mono hi).trans (dimH_sum_one_le _ (by omega))
  let u := dimH (regularParameters n)
  by_contra! hlt
  change u < _ at hlt
  have hut : u ≠ ⊤ := (hlt.trans_le le_top).ne
  have hreal := ENNReal.toReal_strict_mono (by finiteness) hlt
  rw [ENNReal.toReal_natCast,Nat.cast_add,Nat.cast_one] at hreal
  obtain ⟨U,hl,δ,hq⟩ := small_loss hn he (sub_pos.mpr hreal)
  have ht : ENNReal.ofReal (n+1-U.family.loss) ≤ u :=
    (U.family.regular_dim hq).trans (dimH_mono (fun _ hx ↦ ⟨U,hx⟩))
  have hr := ENNReal.toReal_mono hut ht
  rw [ENNReal.toReal_ofReal (by linarith [ENNReal.toReal_nonneg (a := u)])] at hr
  linarith

/-- The remaining dynamical assertion along the regular paths. -/
def RegularComparison : Prop :=
  ∀ n : ℕ, 2 ≤ n → Even n → ∀ x ∈ regularParameters n,
    AlignmentData (exchange (evenOrder n) x)

theorem theoremA_of_regular (h : RegularComparison) : TheoremA := by
  apply theoremA_of_even
  intro n hn he
  rw [← full_regular hn he]
  apply dimH_mono
  intro x hx
  have ht := regular_normalized hx
  exact ⟨ht,by simp,(h n hn he x hx).realize (exchange_preserves _ ht)⟩

end PMix.Reversal
