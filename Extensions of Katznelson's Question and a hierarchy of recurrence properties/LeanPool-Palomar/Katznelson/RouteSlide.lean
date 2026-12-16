module
public import Katznelson.RoutePush

/-! One and the same band works at every mask on the segment. The finite graph determines the steps, not the initial address. -/
@[expose] public section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

variable {S : Set Profile} {P : Plan S} {A : Fleet}

abbrev SlideAt (A : Fleet) {i t : ℕ} (hi : i ≤ t) (b : Fin (q i))
    (x : (A t).C.X) (y z : (A t).C.MasksAt) :=
  Lift (B:=bands t) (slot hi) b (Palette.modulus (t-i+1)) (A t).C.η
    ((A t).C.board x y) ((A t).C.board x z)

namespace Hop
variable (r : Hop P A)
abbrev active (t : ℕ) := enabled P r.n r.i t

theorem out {t : ℕ} (ht : ¬r.active t) : r.delta t = 0 := by
  rw [delta_eq,extend_zero _ _ ht,extend_zero _ _ ht,sub_self]

theorem turn : ∃ b : Fin (q r.i), ∀ t, ∀ ht : r.active t, ∀ x y z, z-y = r.delta t →
    SlideAt A ht.2.1 b x y z := by
  obtain ⟨⟨_,b,j⟩,he⟩ := r.link
  refine ⟨b,fun t ht x y z h => ?_⟩
  let u := here P ht
  have hv : r.w.2 u = r.v.2 u + step P A r.n r.i u b (j u) :=
    congrFun (congrArg Prod.snd he) u
  rw [r.delta_eq] at h
  apply (A t).C.vertical (v:=j u)
  · have hu := congrFun h (slot ht.2.1)
    rw [Pi.sub_apply,Pi.sub_apply,inserted P A ht,inserted P A ht] at hu
    exact sub_eq_iff_eq_add'.mp (hu.trans (sub_eq_iff_eq_add'.mpr hv))
  intro k hk
  have hn : k.val ≠ r.i := fun e => hk (Fin.ext e)
  have hu := congrFun h k
  rw [Pi.sub_apply,Pi.sub_apply,other P A hn,other P A hn,sub_self] at hu
  exact sub_eq_zero.mp hu

end Hop

end Katznelson.Routing
end
