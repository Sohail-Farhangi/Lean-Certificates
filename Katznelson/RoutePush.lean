module
public import Katznelson.RoutePicture

/-! Effect of an endpoint move on an arbitrary initial address, not only on the label of the generating vertex. -/
@[expose] public section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Carry
variable {S : Set Profile} {P : Plan S} {A : Fleet}

namespace Hop
variable (r : Hop P A) (h : Ready A)

open Layout
variable {z z' : Digits}

theorem current_eq (hx : z'.x r.l = z.x r.l + r.high h) :
    current h z' r.l = current h z r.l + (r.dst-r.src) := by
  rw [current,hx,current,high,Dial.move]

theorem horizontal (hx : z'.x r.l = z.x r.l + r.high h) :
    (A r.l).C.G (tops h z r.l) (tops h z' r.l) := by
  have he : tops h z' r.l = tops h z r.l + (r.y-r.x) :=
    congrArg Prod.fst (r.current_eq h hx)
  have hg := (A r.l).C.cayley _ _ (tops h z r.l-r.x) r.edge
  rw [sub_add_cancel,show tops h z r.l-r.x+r.y = tops h z r.l + (r.y-r.x) by abel] at hg
  rwa [he]

theorem discharge (E : Layout A) (hx : z'.x r.l = z.x r.l + r.high h)
    (hd : z'.d r.l = z.d r.l) :
    E.pour h z' r.l - E.pour h z r.l = r.delta := by
  rw [pour,pour,r.current_eq h hx,hd,add_sub_add_right_eq_sub]
  funext t
  by_cases ht : t < r.l
  · simp only [delta,Pi.sub_apply,spill,dite_eq_left ht,Prod.snd_add,
      Prod.snd_sub,Pi.add_apply,add_sub_cancel_left]
  simp [delta,spill,ht]

theorem release (E : Layout A) {n : ℕ} (hr : r.l < n)
    (hx : ∀ t < n, z'.x t = z.x t + if t = r.l then r.high h else 0)
    (hd : ∀ t < n, z'.d t = z.d t) :
    E.masks h n z' - E.masks h n z = r.delta := by
  rw [Layout.masks, Layout.masks,← sum_sub_distrib,sum_eq_single_of_mem r.l (mem_range.mpr hr)]
  · exact r.discharge h E (by simpa using hx r.l hr) (hd _ hr)
  intro t ht hn
  have ht' := mem_range.mp ht
  rw [pour,pour,current,current,hx _ ht',ite_eq_right hn,add_zero,hd _ ht',sub_self]

variable (s : Hop P A)
theorem release_two (E : Layout A) {n : ℕ} (e : r.l < s.l) (hs : s.l < n)
    (hx : ∀ t < n, z'.x t = z.x t +
      ((if t = r.l then r.high h else 0) - (if t = s.l then s.high h else 0)))
    (hd : ∀ t < n, z'.d t = z.d t) :
    E.masks h n z' - E.masks h n z = r.delta - s.delta := by
  have hr := e.trans hs
  let u : Digits := ⟨z.w,fun t => z.x t + if t = r.l then r.high h else 0,z.d⟩
  have hu : E.masks h n u - E.masks h n z = r.delta :=
    r.release h E hr (fun _ _ => rfl) (fun _ _ => rfl)
  have hv : E.masks h n u - E.masks h n z' = s.delta := by
    refine s.release h E hs ?_ (fun t ht => (hd t ht).symm)
    intro t ht
    dsimp only [u]
    rw [hx _ ht,add_assoc,sub_add_cancel]
  rw [← hu,← hv]
  abel

end Hop

end Katznelson.Routing
end
