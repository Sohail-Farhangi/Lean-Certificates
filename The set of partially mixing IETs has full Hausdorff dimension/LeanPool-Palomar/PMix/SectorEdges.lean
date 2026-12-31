module

public import PMix.SectorUnfold

/-! # Identities on the left and right edges -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set PMix.Reversal
open scoped Fin.CommRing
variable {X Γ : Type*} {g : Γ → X → X} {K : Subfield ℝ} {e : K}
    {n : ℕ} [NeZero n] {H V : Axis K g}



theorem lower_pos {i : Fin n} (hi : i ≠ 0) : lower i = i.castSucc := by
  ext
  rw [lower,Fin.val_succ,Fin.val_sub_one_of_ne_zero hi,Fin.val_castSucc]
  exact Nat.sub_add_cancel (Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr hi))

@[simp] theorem lower_zero : lower (0 : Fin n) = Fin.last n := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    ext
    simp [lower]

namespace Board
variable (B : Board e n)

theorem a_nonneg (i : Fin n) : 0 ≤ B.a i.val := by
  by_cases hi : i = 0
  · rw [hi,Fin.val_zero,B.vert.zero]
  exact B.band.pos.le.trans (B.band.above _ (Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr hi))
    (Nat.lt_succ_of_lt i.isLt))

theorem upper (i : Fin n) {y : ℝ} (hy : y ∈ Ico 0 B.D) :
    B.a i.val + y ∈ Ico 0 (B.r i.castSucc) := by
  rw [B.roof]
  exact ⟨add_nonneg (B.a_nonneg _) hy.1,by linarith [hy.2,B.high_ge i]⟩

end Board
namespace Chart
variable {B : Board e n} (C : Chart B H V)

theorem left_up (i : Fin n) {x : ℝ} (hx : x ∈ Ico 0 (e:ℝ)) (y : ℝ) (b : K) :
    V.shift b (B.left C.put i x y) = B.left C.put i x (y + b) := by
  rw [Board.left,C.up _ (B.inside (B.short hx _)),Board.left,add_assoc]

theorem right_up (i : Fin n) {x : ℝ} (hx : x ∈ Ico (-(e:ℝ)) 0) (y : ℝ) (b : K) :
    V.shift b (B.right C.put i x y) = B.right C.put i x (y + b) := by
  rw [Board.right,C.up _ (B.behind i hx),Board.right,add_assoc]

theorem read_left (i : Fin n) {x y : ℝ} (hx : x ∈ Ico 0 (e:ℝ)) (hy : y ∈ Ico 0 B.D) :
    C.read (B.left C.put i x y) = (B.L i.castSucc+x,B.a i.val+y) :=
  C.onTile _ _ _ (B.short hx _) (B.upper i hy)

theorem zero {x : ℝ} (hx : x ∈ Ico 0 (e:ℝ)) (y : ℝ) :
    B.left C.put 0 x y = C.put (B.L (Fin.last n) + x) (B.r (Fin.last n)+y) := by
  rw [C.over _ _ (B.short hx _),Board.left,Fin.castSucc_zero,B.start,B.finish,
    Fin.val_zero,B.vert.zero,zero_add,zero_add]

end Chart
end PMix.Sectors
