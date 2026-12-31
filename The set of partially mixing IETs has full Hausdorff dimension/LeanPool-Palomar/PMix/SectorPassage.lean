module

public import PMix.SectorMiss
public import PMix.SectorIntersect

/-! # A single short horizontal passage produces the crossing -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set
open scoped Fin.CommRing
variable {X Γ : Type*} {g : Γ → X → X} {K : Subfield ℝ} {e : K}
    {n : ℕ} [NeZero n] {H V : Axis K g} {S : Slits H V e n}

/-- Lift all germs by t, apply the vertical offset u of one edge and
advance by its width w. Other copies are separated by local abscissa. -/
structure Passage (S : Slits H V e n) where
  t : K
  u : K
  w : K
  positive : 0 < w
  first : Fin n
  target : Fin n
  other : Fin n
  diff : other ≠ first
  read : X → ℝ
  high : ∀ x : Corner e, ∀ i, read (V.shift t (S.corner x i)) = x.1.val
  through : ∀ x : Corner e,
    H.shift w (V.shift (t + u) (S.corner x first)) = V.shift t (S.corner x target)
  stop : ∀ x : Corner e, ∀ i, i ≠ first →
    read (H.shift w (V.shift (t + u) (S.corner x i))) = x.1.val + (w:ℝ)

namespace Passage
variable (P : Passage S)

theorem lifted (hm : Moves g) (x : Corner e) :
    Crossing g n (V.shift P.t (S.corner x P.target)) := by
  refine S.corners.moved hm x (V.act P.t) ((V.act P.u).trans (H.act P.w) hm)
    P.first P.target P.other P.diff ?_ ?_
  · rw [← P.through x,V.add]
    rfl
  intro a ha b he
  have hh := congrArg P.read he
  rw [Equiv.trans_apply,← V.add,P.stop x a ha,P.high] at hh
  exact (lt_add_of_pos_right _ (show (0:ℝ) < P.w from P.positive)).ne' hh

theorem seed (hm : Moves g) (x : Corner e) :
    Crossing g n (S.corner x P.target) := by
  have h := (V.act P.t).symm.crossing hm (P.lifted hm x)
  rwa [Equiv.symm_apply_apply] at h

end Passage
end PMix.Sectors
