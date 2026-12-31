module

public import PMix.SectorArray

/-! # Signed coordinates on the two sides of each slit -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set
open scoped Fin.CommRing
variable {X Γ : Type*} {g : Γ → X → X} {K : Subfield ℝ} {e : K}
    {n : ℕ} [NeZero n] {H V : Axis K g}

def sector (i : Fin n) (y : ℝ) := if y < 0 then i else i+2

def across (H V : Axis K g) (a b : K) (x : X) :=
  V.shift (-b) (H.shift (-a) x) = H.shift (-a) (V.shift (-b) x)

structure Slits (H V : Axis K g) (e : K) (n : ℕ) [NeZero n] where
  pos : 0 < e
  odd : Odd n
  low : Fin n → ℝ
  high : Fin n → ℝ
  deep : ∀ i, (e:ℝ) ≤ low i
  tall : ∀ i, (e:ℝ) ≤ high i
  left : Fin n → ℝ → ℝ → X
  right : Fin n → ℝ → ℝ → X
  unique : ∀ i j x x' y y', x ∈ Ico 0 (e:ℝ) → x' ∈ Ico 0 (e:ℝ) →
    y ∈ Ico 0 (e:ℝ) → y' ∈ Ico 0 (e:ℝ) → left i x y = left j x' y' →
      x = x' ∧ y = y' ∧ i = j
  west : ∀ (i : Fin n) (a : Ioc (0:K) e) x y, x ∈ Ico 0 (a.val:ℝ) →
    y ∈ Ico (-low i) (high i) →
      H.shift (-a.val) (left i x y) = right (sector i y) (x - a.val) y
  southL : ∀ (i : Fin n) (b : Ioc (0:K) e) x y, x ∈ Ico 0 (e:ℝ) →
    -low i ≤ y - b.val → y < high i →
      V.shift (-b.val) (left i x y) = left i x (y - b.val)
  southR : ∀ (j : Fin n) (b : Ioc (0:K) e) x y, x ∈ Ico (-(e:ℝ)) 0 →
    -low j ≤ y - b.val → y < high (j-2) →
      V.shift (-b.val) (right j x y) = right j x (y - b.val)
  cover : ∀ (a b : Ioc (0:K) e) z, across H V a.val b.val z ∨
    ∃ i x y, x ∈ Ico 0 (a.val:ℝ) ∧ -low i ≤ y - b.val ∧ y < high i ∧ z = left i x y

theorem across.returning {a b : K} {z : X} (h : across H V a b z) :
    box H V a b z = z := by
  simp only [box,Equiv.trans_apply]
  rw [h,← H.add,neg_add_cancel,H.zero,← V.add,neg_add_cancel,V.zero]

namespace Slits
variable (S : Slits H V e n)

def corner (u : Corner e) (i : Fin n) := S.left i u.1.val u.2.val

theorem limits (t : Ioc (0:K) e) : (0:ℝ) < t.val ∧ (t.val:ℝ) ≤ e :=
  ⟨t.property.1,t.property.2⟩

end Slits
end PMix.Sectors
