module

public import PMix.SectorBoard

/-! # Unfolded base coordinates for the suspension -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set PMix.Reversal
open scoped Fin.CommRing
variable {X Γ : Type*} {g : Γ → X → X} {K : Subfield ℝ} {e : K}
    {n : ℕ} [NeZero n] {H V : Axis K g}


structure Chart (B : Board e n) (H V : Axis K g) where
  put : ℝ → ℝ → X
  read : X → ℝ × ℝ
  onTile : ∀ i x y, x ∈ Ico 0 (B.w i) → y ∈ Ico 0 (B.r i) →
    read (put (B.L i + x) y) = (B.L i + x,y)
  disjoint : ∀ i j x x', x ∈ Ico 0 (B.w i) → x' ∈ Ico 0 (B.w j) →
    B.L i + x = B.L j + x' → i = j
  full : ∀ z, ∃ i x y, x ∈ Ico 0 (B.w i) ∧ y ∈ Ico 0 (B.r i) ∧ z = put (B.L i + x) y
  up : ∀ x ∈ Ico 0 B.W, ∀ y (b : K), V.shift b (put x y) = put x (y + b)
  over : ∀ i x, x ∈ Ico 0 (B.w i) → ∀ y, put (B.L i + x) (B.r i + y) = put (B.R i + x) y
  flat : ∀ x y (a : K), x ∈ Ico 0 B.W → x + (a:ℝ) ∈ Ico 0 B.W →
    y ∈ Ico (-(e:ℝ)) (e:ℝ) → H.shift a (put x y) = put (x + a) y
  along : ∀ i x y (a : K), x ∈ Ico 0 (B.w i) → x + (a:ℝ) ∈ Ico 0 (B.w i) →
    y ∈ Ico 0 (B.r i) → H.shift a (put (B.L i + x) y) = put (B.L i + (x + a)) y
  west : ∀ (i : Fin n) (a : Ioc (0:K) e) x y, x ∈ Ico 0 (a.val:ℝ) →
    y ∈ Ico (-B.low i) (B.high i) →
      H.shift (-a.val) (B.left put i x y) = B.right put (sector i y) (x - a.val) y


namespace Board
variable (B : Board e n)
theorem inside {i : Fin (n+1)} {x : ℝ} (h : x ∈ Ico 0 (B.w i)) :
    B.L i + x ∈ Ico 0 B.W :=
  ⟨add_nonneg (B.baseL _).1 h.1,(add_lt_add_right h.2 _).trans_le (B.baseL _).2⟩

theorem short {x : ℝ} (hx : x ∈ Ico 0 (e:ℝ)) (i : Fin (n+1)) :
    x ∈ Ico 0 (B.w i) := ⟨hx.1,hx.2.trans (B.wide i)⟩

theorem behind (i : Fin n) {x : ℝ} (hx : x ∈ Ico (-(e:ℝ)) 0) :
    B.L (lower i) + x ∈ Ico 0 B.W := by
  let j := i-1
  have he : B.L (lower i) = B.L j.castSucc + B.w j.castSucc := B.step j
  rw [he]
  exact ⟨by linarith [hx.1,B.wide j.castSucc,(B.baseL j.castSucc).1],
    by linarith [hx.2,(B.baseL j.castSucc).2]⟩

end Board

end PMix.Sectors
