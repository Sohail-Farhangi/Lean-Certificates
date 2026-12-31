module

public import PMix.SectorAccess
public import PMix.SectorRaised

/-! # The local chart identities needed at a reversal -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set PMix.Reversal
open scoped Fin.CommRing
variable {X Γ : Type*} {g : Γ → X → X} {K : Subfield ℝ} {e : K}
    {n : ℕ} [NeZero n] {H V : Axis K g}

/-- Left index of a lower sector, numbered 1 through n. -/
def lower (i : Fin n) : Fin (n+1) := (i-1).succ

structure Board (e : K) (n : ℕ) [NeZero n] where
  many : 3 ≤ n
  odd : Odd n
  epos : 0 < e
  w : Fin (n+1) → ℝ
  r : Fin (n+1) → ℝ
  a : ℕ → ℝ
  W : ℝ
  D : ℝ
  L : Fin (n+1) → ℝ
  R : Fin (n+1) → ℝ
  vert : Vertices r a
  band : Roof.Room (n+1) a D
  small : (e:ℝ) < D / 16
  wide : ∀ i, (e:ℝ) < w i
  narrower : ∀ i j, i < j → j < Fin.last n → w j + e < w i
  baseL : ∀ i, 0 ≤ L i ∧ L i + w i ≤ W
  baseR : ∀ i, 0 ≤ R i ∧ R i + w i ≤ W
  start : L 0 = 0
  step : ∀ i : Fin n, L i.succ = L i.castSucc + w i.castSucc
  finish : R (Fin.last n) = 0
  kL : ∀ i, L i ∈ K
  kR : ∀ i, R i ∈ K
  kw : ∀ i, w i ∈ K
  kr : ∀ i, r i ∈ K
  ka : ∀ i, i ≤ n+1 → a i ∈ K
  indep : Function.Injective (fun c : Fin (n+1) → ℤ ↦ ∑ i, c i • r i)

namespace Board
variable (B : Board e n)

def low (i : Fin n) := B.a (lower i).val

def high (i : Fin n) := B.a (i.val+1) - B.a (n+1)

def left (put : ℝ → ℝ → X) (i : Fin n) (u v : ℝ) :=
  put (B.L i.castSucc + u) (B.a i.val + v)

def right (put : ℝ → ℝ → X) (i : Fin n) (u v : ℝ) :=
  put (B.L (lower i) + u) (B.low i + v)

theorem high_ge (i : Fin n) : B.D ≤ B.high i :=
  B.band.below _ (Nat.succ_pos _) (Nat.succ_lt_succ i.isLt)

theorem low_ge (i : Fin n) : B.D ≤ B.low i :=
  B.band.above _ (Nat.succ_pos _) (lower i).isLt

theorem ltD : (e:ℝ) < B.D := by linarith [B.small,B.band.pos]

theorem roof (i : Fin n) : B.r i.castSucc = B.a i.val + B.high i := by
  rw [B.vert.roof,Fin.val_castSucc,high,add_sub_assoc]

theorem last : B.r (Fin.last n) = B.a n := by
  rw [B.vert.roof,Fin.val_last,add_sub_cancel_right]

end Board
end PMix.Sectors
