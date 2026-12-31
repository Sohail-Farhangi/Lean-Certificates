module

public import PCoeff.CompassFinal
public import PCoeff.BridgeWords

/-! # Ranks at the conjugate point in a reversed exchange -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed





namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}


namespace Relay
variable {j o h : ℕ} {g v : Fin k → ℝ} {e : ℝ}


namespace Loft
variable {α β : ℝ} {M N : ℕ}

open Prism.Hinge.Strand Matrix
variable {P W : List (Fin k)}

namespace PrismPair
variable {L J : ℝ}


def hub (p : Rows (Fin k)) (x : Fin k → ℝ) (i : Fin k) :=
  (position p.top x i + (position p.top x i + x i))/2

theorem dual_step (hp : p.Valid) (hx : ∀ i, 0 < x i) (hr : p.bottom = p.top.reverse)
    (hl : L = ∑ i, x i) (ha : a ∈ piece p.top x i) :
    a + p.iet x a = L + 2 * (a - hub p x i) := by
  have he := branch_sum hp hr hx hl i
  simp only [branch,Rows.jump] at he
  rw [hub,hp.iet_apply hx ha]
  linarith only [he]

theorem dual_rank (hp : p.Valid) (hx : ∀ i, 0 < x i) (hr : p.bottom = p.top.reverse)
    (hl : L = ∑ i, x i) (ha : a ∈ piece p.top x i) (hf : follows p x U t b) :
    rank (p.iet x) U.length (p.iet x t) (L-a) =
      rank (p.iet x) U.length t (L-p.iet x a) + p.jump (vector U) i := by
  have he := branch_sum hp hr hx hl i
  simp only [branch,Rows.jump] at he
  obtain ⟨g,h,h',_⟩ := chart hp hx hf (i:=i) (u:=position p.top x i+x i-a)
    ⟨sub_nonneg.mpr ha.2.le,by linarith only [ha.1]⟩
  rw [hp.iet_apply hx ha,
    show L-a = position p.bottom x i+(position p.top x i+x i-a) by linarith only [he],
    show L-(a+(position p.bottom x i-position p.top x i)) =
      position p.top x i + (position p.top x i+x i-a) by linarith only [he],
    h,h',Rows.jump]
  ring

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
