module

public import PCoeff.RankChart

/-! # Empirical positions and branchwise translation -/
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


theorem chart_left (hp : p.Valid) (hx : ∀ i, 0 < x i) (hf : follows p x U a b)
    (i : Fin k) :
    rank (p.iet x) U.length a (position p.top x i) = position p.top (vector U) i ∧
    rank (p.iet x) U.length (p.iet x a) (position p.bottom x i) =
      position p.bottom (vector U) i := by
  obtain ⟨g,h,h',hl,_⟩ := chart hp hx hf (i:=i) (u:=0) ⟨le_rfl,(hx i).le⟩
  simpa only [hl rfl,add_zero] using And.intro h h'

theorem chart_right (hp : p.Valid) (hx : ∀ i, 0 < x i) (hf : follows p x U a b)
    (i : Fin k) :
    rank (p.iet x) U.length a (position p.top x i+x i) =
      position p.top (vector U) i + vector U i ∧
    rank (p.iet x) U.length (p.iet x a) (position p.bottom x i+x i) =
      position p.bottom (vector U) i + vector U i := by
  obtain ⟨g,h,h',_,hr⟩ := chart hp hx hf (i:=i) (u:=x i) ⟨(hx i).le,le_rfl⟩
  rw [← hr rfl]
  exact ⟨h,h'⟩

theorem chart_jump (hp : p.Valid) (hx : ∀ i, 0 < x i) (hf : follows p x U a b)
    (hy : y ∈ piece p.top x i) :
    rank (p.iet x) U.length (p.iet x a) (y+p.jump x i) =
      rank (p.iet x) U.length a y + p.jump (vector U) i := by
  obtain ⟨g,h,h',_⟩ := chart hp hx hf (i:=i) (u:=y-position p.top x i)
    ⟨sub_nonneg.mpr hy.1, (sub_le_iff_le_add'.mpr hy.2.le)⟩
  rw [show position p.top x i + (y-position p.top x i) = y by ring] at h
  rw [h,Rows.jump,Rows.jump,show y+(position p.bottom x i-position p.top x i) =
    position p.bottom x i + (y-position p.top x i) by ring,h']
  ring

end RankBand

end PMix.Fixed
