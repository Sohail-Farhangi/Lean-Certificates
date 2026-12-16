module
public import Katznelson.RouteBend

/-! Absolute-rank forms of the segment estimates. This includes the inactive ranks interspersed among actual mask steps. -/
@[expose] public section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Palette Layout
variable {S : Set Profile} {P : Plan S} {A : Fleet}

namespace Bend
variable {r : Hop P A} {x : Tops A} {y z : Masks A} {b : Fin (q r.i)} {e : ℤ}
    (H : Bend r x y z b e)
include H

theorem outside (i : ℕ) (hi : i ≠ r.i) (t j : ℕ) :
    door P A t (x t) (z t) r.a i j = door P A t (x t) (y t) r.a i j := by
  by_cases ht : r.active t
  · exact (H.slide t ht).stable (.inl hi) j
  exact H.rest t ht i j

theorem aside (j : ℕ) (hj : j < q r.i) (he : j ≠ b.val) (t : ℕ) (hi : r.i ≤ t) :
    Close (Palette.tolerance r.i j (t-r.i))
     (door P A t (x t) (z t) r.a r.i j) (door P A t (x t) (y t) r.a r.i j) := by
  by_cases ht : r.active t
  · exact (H.slide t ht).lateral ht.2.2 hj he
  rw [H.rest t ht]
  exact Or.inl (by rw [dist_self]; exact (fine t).1.trans ((fine t).2.2 _ hi _ hj))

theorem forward (t : ℕ) (hi : r.i ≤ t) (hl : t < r.l) :
    Close (Palette.tolerance r.i b.val (t-r.i))
     (door P A t (x t) (z t) r.a r.i b.val)
     (rotated (t-r.i) e (door P A t (x t) (y t) r.a r.i b.val)) := by
  by_cases he : P.atRank t (ask r.i) = r.a
  · right
    simp [door,hi,b.isLt,he,rotated]
  exact (H.slide t ((enabled_iff P r.lt.le).mpr ⟨hi,hl,he⟩)).moving he

theorem segment (F : Layout A) (h : Ready A) (D : ℕ → ℕ) (n : ℕ)
    (u : Digits) (w w' : ℕ → ℤ) :
    Segment (F.cut P n u) (r.record h D) (scene P A w x y) (scene P A w' x z) b.val e := by
  refine ⟨b.isLt,H.sign,?_,?_,?_,?_⟩
  · intro i _ hi j hj d _
    change Close (Palette.tolerance i j d)
      (door P A (i+d) _ _ r.a i j) (door P A (i+d) _ _ r.a i j)
    rw [H.outside i hi]
    exact Or.inl (by rw [dist_self]; exact (allowance d _ (charged i j d)).choose_spec.1)
  · intro j hj he d _
    have hd := H.aside j hj he (r.i+d) (by omega)
    rw [Nat.add_sub_cancel_left] at hd
    exact hd
  · intro d hd
    have hv := H.forward (r.i+d) (by omega) hd
    rw [Nat.add_sub_cancel_left] at hv
    exact hv
  intro t ht hf
  have h' := (enabled_iff P r.lt.le).mpr ht
  have he : r.i+(t-r.i) = t := Nat.add_sub_of_le h'.2.1
  change (door P A (r.i+(t-r.i)) (x (r.i+(t-r.i))) (y (r.i+(t-r.i))) r.a r.i b.val).1 ≠ full at hf
  rw [he] at hf
  exact (H.slide t h').safe h'.2.2 hf

end Bend

end Katznelson.Routing
end
