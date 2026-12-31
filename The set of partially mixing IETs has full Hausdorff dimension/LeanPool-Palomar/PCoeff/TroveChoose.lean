module

public import PCoeff.TroveBalance

/-! # Approximating the total area by large sweeps -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed


namespace Traverse
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock Matrix
open scoped Matrix Classical
variable {k n m : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {i j o w : Fin k}
  {x y z f τ : Fin k → ℝ} {A B U : List (Fin k)}
  {a b c d s t u : ℝ} {G F : Set ℝ}

namespace Bank
open Prism Region
variable {D T K E R : ℝ} {h g : Fin k → ℝ}


namespace Trove
variable {F₀ : Fin k → ℝ}


def RegionAt (p : Rows (Fin k)) (l : List (Arrow (Fin k)))
    (x z : Fin k → ℝ) (D T : ℝ) (w : Fin k) (B : ℝ) :=
  ∃ q v y j, v <+: l ∧ Walk p v q ∧ Widths v x y ∧ Ends q w j ∧ D < y w ∧
    |q.jump y w| = tails D q y ∧ |q.jump y w| ≤ k*D ∧
    height q (undo v z) w ≤ T ∧ B < (y w-D)*height q (undo v z) w

theorem choose (h : Walk p l r) (hp : p.Valid) (hw : Widths l x y)
    (hg : Guard D T p l x z) (hd : 0 < D) (ht : 0 < T)
    (hF : ∀ i, 0 ≤ F₀ i)
    (hb : cap k D T + (∑ i, F₀ i) < purse D T x (height p z) - purse D T y (height r (undo l z))) :
    ∃ w, RegionAt p l x z D T w (F₀ w) := by
  by_contra! hn
  have hc : Pools D T F₀ p l x z := by
    intro q v Y i j hv hh hy he ha
    have hs := hg hv hh hy
    have hq := hh.valid hp
    have hr := (ha.traits hq hd ht hs).1
    have hm : 0 ≤ cap k D T := by unfold cap; positivity
    by_contra! hh'
    exact hn i ⟨q,v,Y,j,hv,hh,hy,he,ha.1,hr,hr.le.trans (end_bound hq hd ha.1 he),
      hs.2 _ ha.1,(le_add_of_nonneg_left hm).trans_lt hh'⟩
  have he := (Trove.balance h hp hw hg hd ht hF hc).1
  linarith only [he,hb]

end Trove
end Bank
end Traverse
end PMix.Fixed
