module
public import Katznelson.RouteBend

/-! For a difference of records the two directed pushes have disjoint support and opposite answers. Each is invisible to the other segment. -/
@[expose] public section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

variable {S : Set Profile} {P : Plan S} {A : Fleet}
    {r s : Hop P A} {y z : Masks A}

theorem two_bends (hr : r.l < s.i) (ha : r.a ≠ s.a) (hd : z-y = r.delta-s.delta)
    (x : Tops A) : (∃ b, Bend r x y z b 1) ∧ (∃ c, Bend s x y z c (-1)) := by
  obtain ⟨b,hb⟩ := r.turn
  obtain ⟨c,hc⟩ := s.turn
  have sep (t : ℕ) (ht : r.active t) (hu : s.active t) : False := by
    have hl : t < r.l := ((enabled_iff P r.lt.le).mp ht).2.1
    exact (hr.trans_le hu.2.1).not_ge hl.le
  have left (t : ℕ) (ht : r.active t) :
      Tilt A ht.2.1 b 1 (x t) (y t) (z t) := by
    refine .inl ⟨rfl,hb _ ht _ _ _ ?_⟩
    have hv := congrFun hd t
    simpa only [Pi.sub_apply,s.out (sep t ht),sub_zero] using hv
  have right (t : ℕ) (ht : s.active t) :
      Tilt A ht.2.1 c (-1) (x t) (y t) (z t) := by
    refine .inr ⟨rfl,hc _ ht _ _ _ ?_⟩
    have hv := congrFun hd t
    rw [Pi.sub_apply,Pi.sub_apply,r.out (fun hh => sep t hh ht),zero_sub] at hv
    rw [← neg_sub (z t) (y t),hv,neg_neg]
  have rest (t : ℕ) (ht : ¬r.active t) (hu : ¬s.active t) : z t = y t := by
    have hv := congrFun hd t
    rw [Pi.sub_apply,Pi.sub_apply,r.out ht,s.out hu,sub_zero] at hv
    exact sub_eq_zero.mp hv
  refine ⟨⟨b,Or.inl rfl,left,?_⟩,⟨c,Or.inr rfl,right,?_⟩⟩
  · intro t ht i j
    by_cases hu : s.active t
    · exact braced ha hu (right t hu) i j
    rw [rest t ht hu]
  intro t ht i j
  by_cases hu : r.active t
  · exact braced ha.symm hu (left t hu) i j
  rw [rest t hu ht]

end Katznelson.Routing
end
