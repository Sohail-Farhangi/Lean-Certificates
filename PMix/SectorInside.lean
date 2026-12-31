module

public import PMix.SectorEdges

/-! # The portions of a box contained in a tile or the common base -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set PMix.Reversal
open scoped Fin.CommRing
variable {X Γ : Type*} {g : Γ → X → X} {K : Subfield ℝ} {e : K}
    {n : ℕ} [NeZero n] {H V : Axis K g}


namespace Chart
variable {B : Board e n} (C : Chart B H V)

theorem in_base (a b : Ioc (0:K) e) {x y : ℝ} (hx : x ∈ Ico 0 B.W)
    (ha : (a.val:ℝ) ≤ x) (hy : y ∈ Ico 0 (b.val:ℝ)) :
    across H V a.val b.val (C.put x y) := by
  have hp := Slits.limits a
  have hq := Slits.limits b
  have hx' : x + ((-a.val:K):ℝ) ∈ Ico 0 B.W := by
    change x + -(a.val:ℝ) ∈ Ico 0 B.W
    exact ⟨by linarith,by linarith [hx.2]⟩
  have hy' : y ∈ Ico (-(e:ℝ)) (e:ℝ) := ⟨by linarith [hy.1],hy.2.trans_le hq.2⟩
  have hy'' : y + ((-b.val:K):ℝ) ∈ Ico (-(e:ℝ)) (e:ℝ) := by
    change y + -(b.val:ℝ) ∈ Ico _ _
    exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
  rw [across,C.flat _ _ _ hx hx' hy',C.up _ hx',C.up _ hx,C.flat _ _ _ hx hx' hy'']

theorem in_tile (a b : Ioc (0:K) e) {i : Fin (n+1)} {x y : ℝ} (hx : x ∈ Ico 0 (B.w i))
    (hy : y ∈ Ico 0 (B.r i)) (ha : (a.val:ℝ) ≤ x) (hb : (b.val:ℝ) ≤ y) :
    across H V a.val b.val (C.put (B.L i + x) y) := by
  have hx' : x + ((-a.val:K):ℝ) ∈ Ico 0 (B.w i) := by
    change x + -(a.val:ℝ) ∈ Ico _ _
    exact ⟨by linarith,by linarith [hx.2,(Slits.limits a).1]⟩
  have hy' : y + ((-b.val:K):ℝ) ∈ Ico 0 (B.r i) := by
    change y + -(b.val:ℝ) ∈ Ico _ _
    exact ⟨by linarith,by linarith [hy.2,(Slits.limits b).1]⟩
  rw [across,C.along _ _ _ _ hx hx' hy,C.up _ (B.inside hx'),C.up _ (B.inside hx),
    C.along _ _ _ _ hx hx' hy']

theorem away (a : Ioc (0:K) e) {i : Fin (n+1)} (hi : i ≠ 0) {x : ℝ} (hx : 0 ≤ x) :
    (a.val:ℝ) ≤ B.L i + x := by
  cases i using Fin.cases with
  | zero => exact (hi rfl).elim
  | succ i =>
    rw [B.step]
    exact le_add_of_le_of_nonneg
      (le_add_of_nonneg_of_le (B.baseL _).1 ((Slits.limits a).2.trans (B.wide _).le)) hx

end Chart
end PMix.Sectors
