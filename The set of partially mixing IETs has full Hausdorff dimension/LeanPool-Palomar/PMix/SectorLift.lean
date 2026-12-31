module

public import PMix.SectorShort

/-! # Lifting the array before the short horizontal passage -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set PMix.Reversal
open scoped Fin.CommRing
variable {X Γ : Type*} {g : Γ → X → X} {K : Subfield ℝ} {e : K}
    {n : ℕ} [NeZero n] {H V : Axis K g}



namespace Board
variable (B : Board e n)

def gap : K := ⟨B.a n - B.a B.narrow.val,
    K.sub_mem (B.ka n (Nat.le_succ n)) (B.ka _ (Nat.le_of_lt (Nat.lt_succ_of_lt B.narrow.isLt)))⟩

def width : K := ⟨B.w B.narrow.castSucc,B.kw _⟩

theorem gap_lt : |(B.gap:ℝ)| < B.D / 8 :=
  B.band.close _ _ (by have := B.many; omega) (Nat.lt_succ_self n) B.start_lt
    (Nat.lt_succ_of_lt B.narrow.isLt)

theorem lift_exists : ∃ t : K, ∀ y ∈ Ico 0 (e:ℝ), y + (t:ℝ) ∈ Ico 0 B.D ∧
    y + ((t + B.gap:K):ℝ) ∈ Ico 0 B.D := by
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show B.D / 4 < B.D / 3 by linarith [B.band.pos])
  refine ⟨⟨q,SubfieldClass.ratCast_mem K q⟩,?_⟩
  intro y hy
  change y + (q:ℝ) ∈ Ico _ _ ∧ y + ((q:ℝ) + (B.gap:ℝ)) ∈ Ico _ _
  simp only [mem_Ico]
  have hh := abs_lt.mp B.gap_lt
  constructor <;> constructor <;> linarith [hy.1,hy.2,B.small]

theorem width_pos : 0 < B.width :=
  lt_trans (show (0:ℝ) < e from B.epos) (B.wide _)

end Board
namespace Chart
variable {B : Board e n} (C : Chart B H V)

theorem no_cross {i : Fin n} (hi : i ≠ B.narrow) {x y : ℝ} (hx : x ∈ Ico 0 (e:ℝ))
    (hy : y ∈ Ico 0 B.D) :
    C.localX (H.shift B.width (B.left C.put i x y)) = x + (B.width:ℝ) := by
  have hw : x + (B.width:ℝ) ∈ Ico 0 (B.w i.castSucc) :=
    ⟨add_nonneg hx.1 (show (0:ℝ) ≤ B.width from B.width_pos.le),
      by change x + B.w B.narrow.castSucc < _; linarith [B.before hi,hx.2]⟩
  rw [Board.left,C.along _ _ _ _ (B.short hx _) hw (B.upper i hy),C.x_pos hw (B.upper i hy)]

end Chart
end PMix.Sectors
