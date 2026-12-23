module
public import Witness.View
/-! Exact comparison of two copies, at all safe internal levels. -/
@[expose] public section
noncomputable section
namespace Witness.Tower.Plan
open Filter MeasureTheory
variable {X : Type*} [MeasurableSpace X] {C : Clock X} (B : Plan C) (T : ℕ → Tile)

theorem crossing {j : ℕ} {n : ZZ} {p : Point X} {i b : ℕ} (hp : B.regular p.1)
    (hs : B.level j p.1 + 1 < C.P j) (ht : b+1 < C.P j) (hi : i < C.radix j)
    (he : (((B.E j).start (C.P j) i + b : ℕ) : ℤ) =
      ((B.E j).start (C.P j) (C.digit j p.1) + B.level j p.1 : ℕ) + n.toAdd) :
    B.view T j ((B.system T).act n p) =
      (b,(B.view T j p).2 + ((T j).color i - (T j).color (C.digit j p.1))) := by

  have h1 : B.level (j+1) p.1 + 1 < C.P (j+1) := by
    rw [B.stack hs]
    exact ((B.E j).level_lt (C.digit_lt j p.1) hs).trans_eq (C.factor j)
  rw [← B.stack hs] at he
  have hv := B.within T hp h1 (((B.E j).level_lt hi ht).trans_eq (C.factor j)) he
  let y := (B.system T).act n p
  have hu := B.unstack (x := y.1) hi ht (congrArg Prod.fst hv)
  have h2 := congrArg Prod.snd hv
  change (B.view T (j+1) y).2 = (B.view T (j+1) p).2 at h2
  rw [B.next_view,B.next_view,hu.1] at h2
  refine Prod.ext hu.2 ?_
  change (B.view T j y).2 = (B.view T j p).2 +
    ((T j).color i - (T j).color (C.digit j p.1))
  rw [sub_eq_iff_eq_add.mp h2]
  abel

theorem offset {j d i n b : ℕ} {p : Point X} (hp : B.regular p.1)
    (hs : B.level j p.1 + 1 < C.P j) (ht : b+1 < C.P j) (hi : i+d < C.radix j)
    (hcol : C.digit j p.1 = i)
    (he : b + C.P j*d + (B.E j).e i = B.level j p.1 + n + (B.E j).e (i+d)) :
    B.view T j (advance (B.system T) n p) =
      (b,(B.view T j p).2 + ((T j).color (i+d) - (T j).color i)) := by
  subst i
  refine B.crossing T hp hs ht hi ?_
  have h1 := (B.E j).start_eq (C.positive j) (C.digit j p.1)
  have h2 := (B.E j).start_eq (C.positive j) (C.digit j p.1+d)
  rw [Nat.mul_add] at h2
  change _ = _ + (n : ℤ)
  omega
end Witness.Tower.Plan
